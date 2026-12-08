-- Prove2me | Definitions.hex_37.hex_82.Def_TCS500_Check_7184
-- name    : TCS500_Check_7184
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:57.171498+00:00
-- url     : https://prove2.me/theorems/37823ada-88af-525e-95ce-26aca5a0999e
-- title:
--   TCS-7184 · Klee’s measure running-time exponent
-- statement:
--   For each fixed integer $d\ge3$, determine to absolute error at most $1/100$ the optimal deterministic running-time exponent
--
--   $$
--   x_{\mathrm{Klee}}(d)=\inf\{a\ge0:\text{some uniform exact algorithm has worst-case time }O_d(n^a)\}.
--   $$
--
--    The task is to compute the exact $d$-dimensional volume of the union of $n$ explicitly given axis-aligned boxes in the real-RAM model below. Programs and constants may depend on fixed $d$, but not on the coordinates or input size. Logarithmic factors in running time are not part of the numerical answer.
--
--   ### Definitions and conventions
--
--   An input is a list of $n\ge 0$ closed boxes $B_i=\prod_{j=1}^d[a_{ij},b_{ij}]$, specified by their 2dn finite real endpoints, with $a_{ij}\le b_{ij}$. Overlaps, coincident endpoints, duplicate boxes and zero side lengths are allowed. The output is the exact Lebesgue measure of $\bigcup_i B_i$, returned as a real number; the empty union has volume zero. For clarity, the real-RAM convention here is deterministic computation with exact real registers, unit-cost copying, addition, subtraction, multiplication, division by nonzero values, comparisons and branching. Random access is through integer addresses. Control and address registers have $O(\log (n+2))$ bits, with any fixed constant factor depending on the algorithm and d; standard arithmetic, comparison, Boolean and shift operations on these words cost one unit. Integers can be converted to real registers, but real values can affect integer control only through comparisons: no floor, bit extraction or arbitrary real-to-integer conversion is available. A program is finite and independent of n and the coordinates; any hard-coded real constants must be algebraic and finitely specified. Input reads, output writes, preprocessing, memory operations and control steps count. Worst-case time is the maximum over all endpoint lists of size n, regardless of coordinate magnitude. No randomness, approximation tolerance, oracle or precomputed advice depending on n is supplied. For a correct uniform deterministic program $A$ in fixed dimension $d$, let $t_{A,d}(n)$ be its worst-case time on $n$ boxes. Define
--
--   $$
--   x_{\mathrm{Klee}}(d)=\inf\{a\ge0:\exists A\ \exists C>0\ \exists n_0\ge1\ \forall n\ge n_0,\ t_{A,d}(n)\le Cn^a\}.
--   $$
--
--    A different uniform program may be selected for each fixed dimension and each exponent bound, but not for each input length. Elementary input access and the cited algorithm give $1\le x_{\mathrm{Klee}}(d)\le d/2$. The infimum need not be attained; in particular a value does not prescribe matching logarithmic factors. A lower bound must concern every permitted exact program, without an unproved complexity assumption.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Word RAM, real RAM and oracle access](https://vaclavrozhon.github.io/atlas/definitions.html#ram), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply one explicitly described real-valued function $a$ on all integers $d\ge3$. Prove in Lean that $|a(d)-x_{\mathrm{Klee}}(d)|\le1/100$ at every point of that domain. A pair of [certified bounding functions](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers) $L,U$ also qualifies if $L(d)\le x_{\mathrm{Klee}}(d)\le U(d)$ and $U(d)-L(d)\le1/50$ everywhere, with $a=(L+U)/2$. Use the specified exact real-RAM model at each fixed dimension. Lower bounds must cover all permitted uniform exact algorithms for that dimension.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : ℕ → ℝ`. Import `Definitions.Def_TCS500_Check_7184` and use `TCS500_Check_7184 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7184, Klee’s measure running-time exponent. https://vaclavrozhon.github.io/atlas/index.html#TCS-7184
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Polyhedra.lean
--   Reference: Klee's measure problem made easy FOCS 2013, pp. 410–419. Read author manuscript dated 3 April 2013 at https://tmc.web.engr.illinois.edu/easyklee4_13.pdf: Introduction, §2 algorithm and analysis, and §3.3 remarks contrasting integer word-RAM speedups with real inputs. https://doi.org/10.1109/FOCS.2013.51

import Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry

def TCS500_Check_7184 (guess : ℕ → ℝ) : Prop :=
  Atlas500.B.tcs7184 guess


