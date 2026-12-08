-- Prove2me | Definitions.hex_b5.hex_3d.Def_TCS500_Check_7516
-- name    : TCS500_Check_7516
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:24.428947+00:00
-- url     : https://prove2.me/theorems/b53d6ee2-7929-52dd-b9fd-ede523f2e164
-- title:
--   TCS-7516 · Asymptotic exponent of the largest cap set
-- statement:
--   Determine, to additive accuracy $0.01$, the exponent
--
--   $$
--   \gamma=\lim_{n\to\infty}\frac{\log_3 M(n)}{n},
--   $$
--
--   where $M(n)$ is the largest size of a subset $A\subseteq\mathbb F_3^n$ such that $x+y+z=0$ for $x,y,z\in A$ implies $x=y=z$.
--
--   ### Definitions and conventions
--
--   The field $\mathbb F_3$ has elements 0, 1 and 2 with arithmetic modulo 3; vector addition is coordinatewise. A set satisfying the stated condition is a cap set: it contains no nonconstant three-term arithmetic progression. The logarithm has base 3. Cartesian products of cap sets are cap sets, so $M(n+m)\ge M(n)M(m)$. Together with $1\le M(n)\le3^n$, this ensures that the limit exists and equals the supremum of the displayed ratios. For ambient size $N=3^n$, the maximum is $N^{\gamma+o(1)}$.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Output a rational number $q$ and a complete Lean-checked proof that $|q-\gamma|\le0.01$. Equivalently, give rational endpoints $L,U$ and prove $L\le\gamma\le U$ and $U-L\le1/50$. Return the rational midpoint $(L+U)/2$.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `q : ℚ`. Import `Definitions.Def_TCS500_Check_7516` and use `TCS500_Check_7516 q` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7516, Asymptotic exponent of the largest cap set. https://vaclavrozhon.github.io/atlas/index.html#TCS-7516
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean
--   Reference: On large subsets of F_q^n with no three-term arithmetic progression Statement, introduction and abstract. https://arxiv.org/abs/1605.09223

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

def TCS500_Check_7516 (q : ℚ) : Prop :=
  TCS500.Full.D.capExponent q


