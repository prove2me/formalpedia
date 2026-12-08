-- Prove2me | Definitions.hex_d8.hex_11.Def_TCS500_Check_6785
-- name    : TCS500_Check_6785
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:28.347484+00:00
-- url     : https://prove2.me/theorems/d8116be6-a664-5c30-b7c9-57b04739261d
-- title:
--   TCS-6785 · Additive-error exponent of linear-size spanners
-- statement:
--   For every fixed real edge-budget coefficient $c\ge1$, determine to absolute error at most $1/100$ the exponent
--
--   $$
--   x_{\mathrm{span}}(c)=\inf\{a\ge0:A_c(n)+1=O_c(n^a)\text{ as }n\to\infty\}.
--   $$
--
--    Here $A_c(n)$, defined below, is the largest, over simple undirected unweighted $n$-vertex graphs, minimum additive all-pairs distance error of a spanning subgraph with at most $\lfloor cn\rfloor$ edges and the same connected components. The edge budget is genuinely linear; no hidden logarithmic factor in the budget is allowed.
--
--   ### Definitions and conventions
--
--   For every $n\geq1$, let $\mathcal G_n$ be the finite set of simple undirected graphs on $[n]$. Every edge has length one. A spanning subgraph $H\subseteq G$ has the same vertices, retains only original edges, and must have the same connected components as $G$. There are no Steiner vertices, shortcut edges or changed edge lengths. Let
--
--   $$
--   \Delta(G,H)=\max_{u,v:\,d_G(u,v)<\infty}\bigl(d_H(u,v)-d_G(u,v)\bigr),\qquad A_c(n)=\max_{G\in\mathcal G_n}\min_{\substack{H\subseteq G,\ |E(H)|\leq\lfloor cn\rfloor\\ H\text{ preserves components}}}\Delta(G,H).
--   $$
--
--    Distances count edges. Pairs with $u=v$ are included, so the maximum is defined and nonnegative even in an edgeless graph. A spanning forest is feasible for $c\geq1$; thus the quantity is finite. This measures optimal structural approximation, not the running time for finding a spanner; no algorithmic cost bound is imposed. The explicit coefficient $c$ makes the source’s unspecified linear-size constant a parameter of the target. Define the exponent
--
--   $$
--   x_{\mathrm{span}}(c)=\inf\{a\ge0:\exists C>0\ \exists n_0\ge1\ \forall n\ge n_0,\ A_c(n)+1\le Cn^a\}.
--   $$
--
--    For each fixed real $c\ge1$, the constants may depend on $c$ and $a$, but not on the graph or $n$. Adding one removes zero-value conventions without changing any positive power of growth. A spanning forest has finite distances at most $n-1$ within its components, so $0\le x_{\mathrm{span}}(c)\le1$. The infimum need not be attained; no ordinary logarithmic-growth limit is assumed. In particular, exponent zero permits polylogarithmic or other subpolynomial error and does not promise bounded error.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Graphs and structural size](https://vaclavrozhon.github.io/atlas/definitions.html#graphs), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply one explicitly described real-valued function $a$ on all real $c\ge1$. Prove in Lean that $|a(c)-x_{\mathrm{span}}(c)|\le1/100$ at every point of that domain. A pair of [certified bounding functions](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers) $L,U$ also qualifies if $L(c)\le x_{\mathrm{span}}(c)\le U(c)$ and $U(c)-L(c)\le1/50$ everywhere, with $a=(L+U)/2$. Use the same edge budget $\lfloor cn\rfloor$ on both sides.
--
--   Submit the description of the function, or of both bounding functions, separately from its correctness proof. Give a definition that identifies the candidate independently of the unknown exponent; taking the defining infimum as the candidate supplies no determination. The proof must establish the error bound for this submitted function.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `answer : ℝ → ℝ`. Import `Definitions.Def_TCS500_Check_6785` and use `TCS500_Check_6785 answer` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6785, Additive-error exponent of linear-size spanners. https://vaclavrozhon.github.io/atlas/index.html#TCS-6785
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean
--   Reference: Graph spanners: a tutorial review §8.4, item 3; PDF page 37 https://arxiv.org/abs/1909.03152

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

def TCS500_Check_6785 (answer : ℝ → ℝ) : Prop :=
  AtlasA.TCS6785 answer


