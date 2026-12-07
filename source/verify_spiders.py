from collections import deque
from itertools import combinations

def spider(m):
    adj = [set()]
    arms = []
    for count in (4*m+1, 4*m+1, 2):
        prev = 0
        arm = [0]
        for _ in range(count):
            u = len(adj)
            adj.append({prev})
            adj[prev].add(u)
            arm.append(u)
            prev = u
        arms.append(arm)
    return adj, arms

def distance(adj, u):
    d = [-1]*len(adj)
    d[u] = 0
    queue = deque([u])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if d[v] < 0:
                d[v] = d[u]+1
                queue.append(v)
    return d

def td(adj, S):
    return all(any(v in S for v in A) for A in adj)

for m in range(1,11):
    adj, arms = spider(m)
    dist = [distance(adj,u) for u in range(len(adj))]
    ecc = [max(d) for d in dist]
    B = [u for u,e in enumerate(ecc) if e==max(ecc)]
    r = min(ecc)
    e = max(min(d[u] for u in B) for d in dist)
    D = {0, arms[2][1]} | {arm[4*j+t] for arm in arms[:2] for j in range(1,m+1) for t in (-1,0)}
    assert td(adj,D)
    assert set(B)=={arms[0][-1],arms[1][-1]}
    assert r==4*m+1 and e==4*m+3 and len(D)==4*m+2
    if m==1:
        exact = next(k for k in range(len(adj)) if any(td(adj,set(S)) for S in combinations(range(len(adj)),k)))
        assert exact==len(D)==6
    print(f"m={m}, n={len(adj)}, radius={r}, ecc(B)={e}, constructed |D|={len(D)}")
