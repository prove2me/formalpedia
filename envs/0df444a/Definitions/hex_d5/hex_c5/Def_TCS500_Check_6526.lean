-- Prove2me | Definitions.hex_d5.hex_c5.Def_TCS500_Check_6526
-- name    : TCS500_Check_6526
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:20.301155+00:00
-- url     : https://prove2.me/theorems/d5c509db-472c-5894-8274-97275d794f81
-- title:
--   TCS-6526 · Weak $\varepsilon$-net size exponent
-- statement:
--   For every fixed integer $d\ge2$, determine to absolute error at most $1/100$ the exponent
--
--   $$
--   x_{\mathrm{net}}(d)=\inf\{a\ge0:f_d(\varepsilon)=O_d(\varepsilon^{-a})\text{ as }\varepsilon\downarrow0\}.
--   $$
--
--    The function $f_d(\varepsilon)$, defined below, is the worst-case minimum cardinality of a weak $\varepsilon$-net hitting all convex sets that contain at least an $\varepsilon$ fraction of a finite point set in $\mathbb R^d$. Net points may lie outside the input set. The requested answer concerns the exponent, with no requirement to determine logarithmic factors.
--
--   ### Definitions and conventions
--
--   Let $P\subset\mathbb R^d$ be any nonempty finite set of distinct points, and let $0<\varepsilon\leq1/2$ be real. A weak $\varepsilon$-net is a finite set $N\subset\mathbb R^d$ such that $N\cap C\ne\varnothing$ for every convex set $C\subseteq\mathbb R^d$ satisfying $|P\cap C|\geq\varepsilon|P|$. A set is convex if it contains the segment joining any two of its points. All convex ranges, including unbounded and lower-dimensional ones, are allowed; no restriction to halfspaces, simplices or a given finite family is made. Equivalently it is enough to hit $\operatorname{conv}(Q)$ for every $Q\subseteq P$ with $|Q|\geq\lceil\varepsilon|P|\rceil$, so using only closed convex ranges gives the same condition. Net points can lie anywhere in $\mathbb R^d$ and need not belong to $P$. Put $w(P,\varepsilon)=\min\{|N|:N\text{ is a weak }\varepsilon\text{-net for }P\}$ and $f_d(\varepsilon)=\sup_{P\subset\mathbb R^d,\,0<|P|<\infty}w(P,\varepsilon)$. The minimum exists since $N=P$ is feasible. The supremum ranges over every size and configuration with the same fixed dimension and accuracy; a bound depending on $|P|$ is not a bound on $f_d$. The weak-net theorem ensures $f_d(\varepsilon)<\infty$. There is no general-position, rational-coordinate, uniform-measure-on-space, algorithmic or randomized guarantee in the target: the only measure is the uniform counting measure on the given finite set. The problem measures extremal cardinality, not construction time. For each fixed integer $d\ge2$, define
--
--   $$
--   x_{\mathrm{net}}(d)=\inf\{a\ge0:\exists C>0\ \exists\varepsilon_0\in(0,1/2]\ \forall\varepsilon\in(0,\varepsilon_0],\ f_d(\varepsilon)\le C\varepsilon^{-a}\}.
--   $$
--
--    Constants may depend on $d$ and $a$, but not on the accuracy or point set. The classical polynomial upper bound and inverse-accuracy lower bound give $1\le x_{\mathrm{net}}(d)\le d$, so every requested value is a finite real number. The infimum need not be attained; a polylogarithmic factor in $1/\varepsilon$ does not change the exponent. Different fixed dimensions may use different constants, with no uniform bound on their growth requested.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply one explicitly described real-valued function $a$ on all integers $d\ge2$. Prove in Lean that $|a(d)-x_{\mathrm{net}}(d)|\le1/100$ at every point of that domain. A pair of [certified bounding functions](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers) $L,U$ also qualifies if $L(d)\le x_{\mathrm{net}}(d)\le U(d)$ and $U(d)-L(d)\le1/50$ everywhere, with $a=(L+U)/2$. The weak-net asymptotics take $\varepsilon$ to zero at each fixed dimension.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : ℕ → ℝ`. Import `Definitions.Def_TCS500_Check_6526` and use `TCS500_Check_6526 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6526, Weak $\varepsilon$-net size exponent. https://vaclavrozhon.github.io/atlas/index.html#TCS-6526
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Geometry.lean
--   Reference: An Improved Bound for Weak Epsilon-Nets in the Plane Introduction, definition of f_d, lower-bound discussion and Theorem 1.1; FOCS 2018, later JACM 2022. https://arxiv.org/abs/1808.02686

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

def TCS500_Check_6526 (guess : ℕ → ℝ) : Prop :=
  Atlas500.B.tcs6526 guess


