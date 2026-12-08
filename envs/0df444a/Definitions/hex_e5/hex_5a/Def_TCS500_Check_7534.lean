-- Prove2me | Definitions.hex_e5.hex_5a.Def_TCS500_Check_7534
-- name    : TCS500_Check_7534
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:06.651782+00:00
-- url     : https://prove2.me/theorems/e55a22b4-e53b-5565-ac04-40428b161e9c
-- title:
--   TCS-7534 · Exponential growth base of the diagonal Ramsey numbers
-- statement:
--   For $n\ge2$, let $R(n,n)$ be the least $N$ such that every red–blue coloring of the edges of $K_N$ contains a monochromatic $K_n$. Determine whether the exponential base
--
--   $$
--   b=\lim_{n\to\infty} R(n,n)^{1/n}
--   $$
--
--   exists. If it exists, determine $b$ to absolute error at most $1/100$. If it fails to exist, prove divergence.
--
--   ### Definitions and conventions
--
--   The complete graph $K_N$ has vertex set $\{1,\ldots,N\}$ and one edge for each unordered pair of distinct vertices. The coloring assigns either color to each edge. A monochromatic $K_n$ is a set of $n$ vertices whose pairwise edges all have the same color. Finite Ramsey’s theorem makes $R(n,n)$ a positive finite integer. Set $b_n=R(n,n)^{1/n}$, taking the positive real root. The elementary bound $R(n,n)\le\binom{2n-2}{n-1}$ bounds this sequence.
--
--   If the limit exists, $R(n,n)=(b+o(1))^n$. The numerical tolerance applies to the base $b$ itself. Convergence means that for each real $\eta>0$ there is a threshold beyond which $|b_n-b|<\eta$.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Graphs and structural size](https://vaclavrozhon.github.io/atlas/definitions.html#graphs), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Give a complete Lean-checked proof of one of two outcomes. For convergence, prove that $b_n$ has a limit, supply an independently specified real $a$, and prove $|a-b|\le1/100$. After proving convergence, [certified bounds](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers) on $b$ of width at most $1/50$ also qualify via their midpoint. For divergence, prove that $\liminf b_n<\limsup b_n$, or an equivalent failure of convergence. Narrow bounds on the two limiting extrema alone leave the existence question open.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `answer : Option ℝ`. Import `Definitions.Def_TCS500_Check_7534` and use `TCS500_Check_7534 answer` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7534, Exponential growth base of the diagonal Ramsey numbers. https://vaclavrozhon.github.io/atlas/index.html#TCS-7534
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean
--   Reference: Does the Ramsey limit exist? What is the limit? The 1947 conjecture on existence and the separate problem asking for the value. https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/RamseyLimit.html

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

def TCS500_Check_7534 (answer : Option ℝ) : Prop :=
  TCS500.Full.D.ramseyBase answer


