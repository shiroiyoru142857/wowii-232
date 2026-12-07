# WOWII 第 232 题：LaTeX 与 Lean 4

- `WOWII-232-manuscript.tex`：两页中文论文的完整 LaTeX 源码。论文给出对任意有限连通非平凡简单图的全阶证明、三点推广、奇偶改进和取等构造；并补引 AI Village 先前公开的有限搜索。
- `WOWII232.lean`：Lean 4.19.0 代码，无 Mathlib 依赖、无 `sorry` 或额外声明的公理。
- `lean-verification.txt`：实际编译日志和 Lean 内核报告的公理依赖。
- `verify_spiders.py`：用 Python 复核无限取等族的前十个例子，独立穷举其中的 13 顶点例子。

## 复现命令

安装 Noto Serif CJK SC 和含常用 LaTeX 宏包的 TeX Live，再运行 XeLaTeX 两次。若通过 elan 安装 Lean，`lean-toolchain` 会选定版本。

```sh
xelatex -interaction=nonstopmode -halt-on-error WOWII-232-manuscript.tex
xelatex -interaction=nonstopmode -halt-on-error WOWII-232-manuscript.tex
lean -DwarningAsError=true WOWII232.lean
python verify_spiders.py
```

## 形式化覆盖范围

- `peripheral_triplet` 从有限距离空间的周缘定义取出三个终端点。
- `core_three_point`、`core_periphery_bound` 从连通支配核心的三脚架证书推出三点界和周缘界。
- `component_refinement`、`parity_refinement`、`wowii232_of_certificate` 从分量和连接路径的计数证书推出原题及更强的奇偶界。
- `Example.metric_values`、`Example.minimum_total_size_two` 和 `Example.sharp_example` 核验五顶点取等例的边表、距离、全支配数和相应证书。

**尚未端到端形式化。** Lean 文件没有从任意连通简单图中自动构造上述三脚架证书与分量连接证书；相关构造由论文给出。整个全阶数学论证不依赖有限算例。
