-- Prove2me | Definitions.hex_50.hex_8a.Def_TCS500_Check_1029
-- name    : TCS500_Check_1029
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:52.851526+00:00
-- url     : https://prove2.me/theorems/508a6236-ebad-5e5a-93f8-ebe7627f7898
-- title:
--   TCS-1029 · Sharp graph-removal bounds for fixed patterns
-- statement:
--   Determine the asymptotic order of the extremal copy-count function $M_H(\varepsilon,n)$ defined below, for every fixed connected finite simple graph $H$ with at least two edges. Both the proximity parameter $\varepsilon$ and the graph order $n$ vary. The requested precision is matching upper and lower bounds up to multiplicative constants depending only on $H$, uniformly over all feasible pairs $(\varepsilon,n)$. Thus the answer must specify bounds $B_H(\varepsilon,n)>0$ and prove that, for each such $H$, there are constants $0<c_H\le C_H<\infty$ such that
--
--   $$
--   c_H B_H(\varepsilon,n)\le M_H(\varepsilon,n)\le C_H B_H(\varepsilon,n)
--   $$
--
--    for every feasible pair. The copies are ordinary subgraphs, with extra edges allowed.
--
--   ### Definitions and conventions
--
--   Write $[n]=\{1,\ldots,n\}$, and let $t=|V(H)|$. All graphs are undirected and have neither loops nor multiple edges. A graph is $H$-free if there is no injective map $\phi:V(H)\to V(G)$ taking every edge of $H$ to an edge of $G$; nonedges of $H$ impose no restriction. Let $r_H(G)$ be the least number of edges that must be deleted from $G$ to make it $H$-free. Allowing edge additions as well cannot decrease this minimum. Use the source's adjacency-matrix distance $d_H(G)=2r_H(G)/n^{2}$: each changed undirected edge changes two matrix entries. Say that $G$ is $\varepsilon$-far when $d_H(G)>\varepsilon$, with a strict inequality. Define $N_H(G)$ to be the number of $t$-element subsets $S\subseteq[n]$ for which $G[S]$ contains an ordinary copy of $H$, counting each such subset once even if it supports several embeddings. This fixes the copy convention suggested by the source's random-subset test; counting injective labelled embeddings instead changes the count by factors between one and $t!$. A feasible pair is a rational $\varepsilon\in(0,1)$ and an integer $n\ge t$ for which at least one graph on $[n]$ has $d_H(G)>\varepsilon$. On precisely this domain, set
--
--   $$
--   M_H(\varepsilon,n)=\min\{N_H(G):V(G)=[n],\ d_H(G)>\varepsilon\}.
--   $$
--
--    The minimum is over a nonempty finite set, so it is a positive integer. No value is requested for an infeasible pair. The constants in the matching bounds may depend on the whole fixed pattern $H$, but not on $n$ or $\varepsilon$; in particular, $\varepsilon$ may decrease with $n$. The target is the growth of this extremal function, not the running time of enumerating graphs. No extra minimum-degree, regularity, randomness or sparsity promise is imposed on $G$.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Graphs and structural size](https://vaclavrozhon.github.io/atlas/definitions.html#graphs).
--
--   ### Answer criterion
--
--   Supply the matching asymptotic bounds in the formal statement and a complete Lean-checked proof of both inequalities for every permitted pattern and feasible parameter pair. The lower inequality must hold for every graph at the stated distance, and the upper inequality must establish existence of graphs with the claimed copy count. Merely restating the defining minimization, tabulating finitely many values, giving one-sided bounds, or establishing only that some positive removal bound exists does not meet this growth target. The precision here is a multiplicative constant factor depending only on the pattern, not additive $1/100$ accuracy on a normalized copy density.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `B : (h : ℕ) → TCS500.Full.D.UG h → ℚ → ℕ → ℝ`. Import `Definitions.Def_TCS500_Check_1029` and use `TCS500_Check_1029 B` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-1029, Sharp graph-removal bounds for fixed patterns. https://vaclavrozhon.github.io/atlas/index.html#TCS-1029
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/GraphTargets.lean
--   Reference: Introduction to Property Testing (April 2017 manuscript) Definition 8.2, printed p. 163; Definition 8.16, Open Problem 8.17, Theorem 8.18 and footnotes 39–42, printed pp. 182–183 (PDF pp. 209–210). Local saved edition: library/pdf/goldreich2017.pdf. https://www.wisdom.weizmann.ac.il/~oded/PDF/pt-v3.pdf

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

def TCS500_Check_1029 (B : (h : ℕ) → TCS500.Full.D.UG h → ℚ → ℕ → ℝ) : Prop :=
  TCS500.Full.D.removalBounds B


