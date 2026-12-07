import Lean

/-!
WOWII 232: proof kernel for the metric and component counting argument.
The paper constructs a tripod certificate from any connected dominating set
and a connector certificate from any total dominating set. The constructions
themselves are not formalized here.
-/
namespace WOWII232
universe u

def maxOn {α : Type u} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (maxOn f xs)

def minOn {α : Type u} (f : α → Nat) (seed : Nat) : List α → Nat
  | [] => seed
  | x :: xs => min (f x) (minOn f seed xs)

theorem le_maxOn_of_mem {α : Type u} (f : α → Nat) {xs : List α}
    {x : α} (hx : x ∈ xs) : f x ≤ maxOn f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem maxOn_le {α : Type u} (f : α → Nat) (xs : List α) (n : Nat)
    (h : ∀ x ∈ xs, f x ≤ n) : maxOn f xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

theorem maxOn_attained {α : Type u} (f : α → Nat) (xs : List α) (h : xs ≠ []) :
    ∃ x ∈ xs, f x = maxOn f xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp,by simp [maxOn]⟩
    | cons y ys =>
      obtain ⟨z,hz,he⟩ := ih (by simp)
      by_cases hle : maxOn f (y :: ys) ≤ f x
      · exact ⟨x, List.mem_cons_self, (Nat.max_eq_left hle).symm⟩
      · exact ⟨z,List.mem_cons_of_mem x hz,he.trans (Nat.max_eq_right (by omega)).symm⟩

theorem minOn_le_of_mem {α : Type u} (f : α → Nat) (seed : Nat)
    {xs : List α} {x : α} (hx : x ∈ xs) : minOn f seed xs ≤ f x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hm)

theorem minOn_le_seed {α : Type u} (f : α → Nat) (seed : Nat) (xs : List α) :
    minOn f seed xs ≤ seed := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih

/-- A finite metric: in the graph application d is the shortest-path metric. -/
structure FiniteMetric (V : Type u) where
  univ : List V
  complete : ∀ v : V, v ∈ univ
  nonempty : univ ≠ []
  d : V → V → Nat
  symm : ∀ v w, d v w = d w v
  triangle : ∀ u v w, d u w ≤ d u v + d v w

namespace FiniteMetric
variable {V : Type u} (G : FiniteMetric V)

def ecc (v : V) : Nat := maxOn (G.d v) G.univ
def diam : Nat := maxOn G.ecc G.univ
def rad : Nat := minOn G.ecc G.diam G.univ

def B : List V :=
  G.univ.filter (fun v => decide (G.ecc v = G.diam))

theorem mem_B (v : V) : v ∈ G.B ↔ G.ecc v = G.diam := by
  simp [B,G.complete]

def toB (v : V) : Nat := minOn (G.d v) G.diam G.B
def eccB : Nat := maxOn G.toB G.univ

theorem rad_le_ecc (v : V) : G.rad ≤ G.ecc v :=
  minOn_le_of_mem _ _ (G.complete v)

theorem distance_le_ecc (u v : V) : G.d u v ≤ G.ecc u :=
  le_maxOn_of_mem _ (G.complete v)

theorem diameter_endpoints :
    ∃ u v, u ∈ G.B ∧ v ∈ G.B ∧ G.d u v = G.diam := by
  obtain ⟨u,_,hu⟩ := maxOn_attained G.ecc G.univ G.nonempty
  obtain ⟨v,_,hv⟩ := maxOn_attained (G.d u) G.univ G.nonempty
  have h : G.d u v = G.diam := hv.trans hu
  refine ⟨u,v,(G.mem_B _).2 hu,(G.mem_B _).2 ?_,h⟩
  have hle := le_maxOn_of_mem G.ecc (G.complete v)
  have hge := G.distance_le_ecc v u
  rw [G.symm v u,h] at hge
  exact Nat.le_antisymm hle hge

theorem peripheral_triplet :
    ∃ x y z, G.eccB ≤ G.d x y ∧ G.eccB ≤ G.d x z ∧ G.eccB ≤ G.d y z := by
  obtain ⟨x,y,hx,hy,hxy⟩ := G.diameter_endpoints
  obtain ⟨z,_,hz⟩ := maxOn_attained G.toB G.univ G.nonempty
  have hd : G.toB z ≤ G.diam := minOn_le_seed _ _ _
  have ha : G.toB z ≤ G.d z x := minOn_le_of_mem _ _ hx
  have hb : G.toB z ≤ G.d z y := minOn_le_of_mem _ _ hy
  change G.toB z = G.eccB at hz
  rw [G.symm z x] at ha
  rw [G.symm z y] at hb
  exact ⟨x,y,z,by rw [hxy,←hz]; exact hd,by rwa [←hz],by rwa [←hz]⟩

/-- Arms a,b,c and leftover edge count s for the three chosen points of a core.
The hub is an ambient vertex, and the cover inequality includes one extra step
from the dominating core to an arbitrary ambient vertex. -/
structure Tripod (size : Nat) (x y z : V) where
  hub : V
  a : Nat
  b : Nat
  c : Nat
  s : Nat
  budget : a + b + c + s + 1 ≤ size
  xy : G.d x y ≤ a + b
  xz : G.d x z ≤ a + c
  yz : G.d y z ≤ b + c
  hubCover : ∀ w : V, G.d hub w ≤ max a (max b c) + s + 1

structure Core where
  size : Nat
  inside : V → Prop
  cover : ∀ v : V, ∃ w, inside w ∧ G.d v w ≤ 1
  tripods : ∀ x y z : V, inside x → inside y → inside z →
    Nonempty (G.Tripod size x y z)

private theorem tripod_arithmetic
    (a b c s L r τ : Nat)
    (budget : a + b + c + s + 1 ≤ L)
    (hxy : τ ≤ a + b + 2) (hxz : τ ≤ a + c + 2) (hyz : τ ≤ b + c + 2)
    (hr : r ≤ max a (max b c) + s + 1) :
    r + τ ≤ L + 2 := by
  omega

private theorem projected_pair {v w v' w' : V} (hv : G.d v v' ≤ 1)
    (hw : G.d w w' ≤ 1) : G.d v w ≤ G.d v' w' + 2 := by
  have h1 := G.triangle v v' w
  have h2 := G.triangle v' w' w
  rw [G.symm w' w] at h2
  omega

theorem core_three_point (K : G.Core) (x y z : V) (τ : Nat)
    (hxy : τ ≤ G.d x y) (hxz : τ ≤ G.d x z) (hyz : τ ≤ G.d y z) :
    G.rad + τ ≤ K.size + 2 := by
  obtain ⟨x',hx',hxa⟩ := K.cover x
  obtain ⟨y',hy',hya⟩ := K.cover y
  obtain ⟨z',hz',hza⟩ := K.cover z
  obtain ⟨T⟩ := K.tripods x' y' z' hx' hy' hz'
  have h1 := G.projected_pair hxa hya
  have h2 := G.projected_pair hxa hza
  have h3 := G.projected_pair hya hza
  have hrad : G.rad ≤ max T.a (max T.b T.c) + T.s + 1 :=
    Nat.le_trans (G.rad_le_ecc T.hub) (maxOn_le _ _ _ (fun w _ => T.hubCover w))
  have ht1 := T.xy
  have ht2 := T.xz
  have ht3 := T.yz
  exact tripod_arithmetic T.a T.b T.c T.s K.size G.rad τ
    T.budget (by omega) (by omega) (by omega) hrad

theorem core_periphery_bound (K : G.Core) : G.rad + G.eccB ≤ K.size + 2 := by
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := G.peripheral_triplet
  exact G.core_three_point K x y z G.eccB hxy hxz hyz

/-- Counts of induced components and of added vertices per connector. -/
structure Connector where
  core : G.Core
  totalSize : Nat
  blocks : List Nat
  blocks_nonempty : blocks ≠ []
  blocks_sum : blocks.sum = totalSize
  block_ge_two : ∀ b ∈ blocks, 2 ≤ b
  connectors : List Nat
  connectors_len : connectors.length + 1 = blocks.length
  connector_le_two : ∀ b ∈ connectors, b ≤ 2
  size_of_core : core.size ≤ totalSize + connectors.sum

private theorem sum_lower_two (xs : List Nat) (h : ∀ x ∈ xs, 2 ≤ x) :
    2 * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp
    omega

private theorem sum_upper_two (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 2) :
    xs.sum ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp
    omega

theorem component_refinement (C : G.Connector) :
    G.rad + G.eccB ≤ C.totalSize + 2 * C.blocks.length := by
  have h0 := G.core_periphery_bound C.core
  have h1 := sum_upper_two C.connectors C.connector_le_two
  have h2 := C.connectors_len
  have h3 := C.size_of_core
  omega

theorem parity_refinement (C : G.Connector) :
    G.rad + G.eccB ≤ 2 * C.totalSize - (C.totalSize % 2) := by
  have h := G.component_refinement C
  have hcount := sum_lower_two C.blocks C.block_ge_two
  have hs := C.blocks_sum
  omega

theorem wowii232_of_certificate (C : G.Connector) :
    G.rad + G.eccB ≤ 2 * C.totalSize :=
  Nat.le_trans (G.parity_refinement C) (Nat.sub_le _ _)

#print axioms peripheral_triplet
#print axioms core_three_point
#print axioms component_refinement
#print axioms parity_refinement
#print axioms wowii232_of_certificate

end FiniteMetric

namespace Example

private theorem allFinZero (P : Fin 0 → Prop) : (∀ x, P x) ↔ True :=
  ⟨fun _ => trivial, fun _ x => Fin.elim0 x⟩

/-- Triangle 0,1,2; pendant 3 at 0 and pendant 4 at 1. -/
def vertices : List (Fin 5) := List.finRange 5
def edges : List (Fin 5 × Fin 5) := [(0,1),(1,2),(2,0),(0,3),(1,4)]
def adj (u v : Fin 5) : Bool :=
  edges.any (fun (a,b) => (u == a && v == b) || (u == b && v == a))

def reachesWithin (u v : Fin 5) : Nat → Bool
  | 0 => u == v
  | k+1 => u == v || vertices.any (fun w => adj u w && reachesWithin w v k)

def dist (u v : Fin 5) : Nat :=
  ((List.range 5).find? (fun k => reachesWithin u v k)).getD 5

private theorem memVertices : ∀ v : Fin 5, v ∈ vertices := by
  simp only [Fin.forall_fin_succ,allFinZero,and_true]
  decide

def metric : FiniteMetric (Fin 5) where
  univ := vertices
  complete := memVertices
  nonempty := by decide
  d := dist
  symm := by simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide
  triangle := by
    have h : vertices.all (fun u => vertices.all (fun v => vertices.all
        (fun w => decide (dist u w ≤ dist u v + dist v w)))) = true := by decide
    intro u v w
    have hu := List.all_eq_true.mp h u (memVertices u)
    have hv := List.all_eq_true.mp hu v (memVertices v)
    have hw := List.all_eq_true.mp hv w (memVertices w)
    exact of_decide_eq_true hw

def picked (mask : Nat) (v : Fin 5) : Bool := mask.testBit v.val
def size (mask : Nat) : Nat := (vertices.filter (picked mask)).length
def totalDominates (mask : Nat) : Bool :=
  vertices.all (fun u => vertices.any (fun v => adj u v && picked mask v))

theorem minimum_total_size_two :
    size 3 = 2 ∧ totalDominates 3 = true ∧
    (List.range 32).all (fun m => decide (size m ≥ 2) || !totalDominates m) = true := by
  decide

theorem metric_values :
    metric.diam = 3 ∧ metric.rad = 2 ∧ metric.eccB = 2 ∧ metric.B = [3,4] := by
  decide

private def firstPair (v : Fin 5) : Prop := v = 0 ∨ v = 1

private theorem coverPair : ∀ v : Fin 5, ∃ w : Fin 5, firstPair w ∧ metric.d v w ≤ 1 := by
  simp only [Fin.forall_fin_succ,allFinZero,and_true]
  refine ⟨⟨0,Or.inl rfl,by decide⟩,⟨1,Or.inr rfl,by decide⟩,
    ⟨0,Or.inl rfl,by decide⟩,⟨0,Or.inl rfl,by decide⟩,
    ⟨1,Or.inr rfl,by decide⟩⟩

private theorem tripodPair (x y z : Fin 5) (hx : firstPair x)
    (hy : firstPair y) (hz : firstPair z) : Nonempty (metric.Tripod 2 x y z) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
  · exact ⟨⟨0,0,0,0,1,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨0,0,0,1,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨0,0,1,0,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨1,1,0,0,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨0,1,0,0,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨1,0,1,0,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨1,0,0,1,0,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩
  · exact ⟨⟨1,0,0,0,1,by decide,by decide,by decide,by decide,by
      simp only [Fin.forall_fin_succ,allFinZero,and_true]; decide⟩⟩

def certificate : metric.Connector where
  core := ⟨2,firstPair,coverPair,tripodPair⟩
  totalSize := 2
  blocks := [2]
  blocks_nonempty := by decide
  blocks_sum := by decide
  block_ge_two := by simp
  connectors := []
  connectors_len := by decide
  connector_le_two := by simp
  size_of_core := by decide

theorem sharp_example : metric.rad + metric.eccB = 2 * certificate.totalSize := by
  decide

#print axioms minimum_total_size_two
#print axioms metric_values
#print axioms sharp_example

end Example

end WOWII232
