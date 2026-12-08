-- Prove2me | Definitions.hex_55.hex_a0.Def_TCS500_Check_7381
-- name    : TCS500_Check_7381
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:43.47947+00:00
-- url     : https://prove2.me/theorems/55a0a23c-5642-5f9c-9427-18c6e87c7e95
-- title:
--   TCS-7381 · Asymptotic random-order ratio of Best Fit bin packing
-- statement:
--   Determine the asymptotic random-order ratio
--
--   $$
--   R_{\mathrm{BF}}=\lim_{M\to\infty}\sup_{I:\operatorname{OPT}(I)\ge M}\frac{\mathbb E_{\pi}[\mathrm{BF}(I^\pi)]}{\operatorname{OPT}(I)}
--   $$
--
--    of the Best Fit bin-packing algorithm. Benchmark acceptance requires absolute error at most $1/100$ in this dimensionless constant; exact determination also qualifies.
--
--   ### Definitions and conventions
--
--   An instance $I=(s_1,\ldots,s_N)$ is any finite nonempty labelled list of real item sizes in $(0,1]$. A bin has capacity one. A packing assigns every item to a bin with total assigned size at most one, and $\operatorname{OPT}(I)$ is the minimum number of nonempty bins over all packings. There is no bound on the number of distinct sizes or a positive lower bound on the smallest size.
--
--   Best Fit starts with no bins. For an arriving item of size $s$, among all existing bins of load at most $1-s$, it selects one of maximum load and puts the item there. It opens a new bin only if none can accommodate the item. Equal-load ties are broken by the bin's creation order, earliest first. Items are never moved afterward. $\mathrm{BF}(I^\pi)$ is the final bin count when labels arrive in the order specified by $\pi$, uniformly distributed over all $N!$ permutations. Repeated sizes still have distinct labels. The only randomness is this permutation; the adversary fixes the entire list before it is sampled.
--
--   For every positive integer $M$, the supremum ranges over lists of arbitrary length whose optimal bin count is at least $M$. These tail suprema are nonincreasing and bounded, so the displayed limit is well defined. Equivalently it is the limsup, as $m\to\infty$, of the largest expected ratio among instances with optimum exactly $m$. It is not the supremum over all finite optimum sizes: that latter absolute random-order ratio can differ. Nor is it the ratio of two expectations over independently sampled item sizes. Expectations here condition on a fixed adversarial multiset, whose optimum is deterministic.
--
--   The scientific target is the asymptotic constant, with vanishing additive effects measured relative to the optimal bin count. The numerical benchmark tolerance is an acceptance rule for that constant, not a multiplicative relaxation of the packing algorithm or a proof of an exact conjectured value.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Online cost and competitive ratio](https://vaclavrozhon.github.io/atlas/definitions.html#online), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a mathematically specified real number $a$ and a complete Lean-checked proof that $|a-R_{\mathrm{BF}}|\le1/100$. A proved interval of width at most $1/50$ qualifies by its midpoint, and an exact value qualifies. Write $r(I)=\mathbb E_\pi[\mathrm{BF}(I^\pi)]/\operatorname{OPT}(I)$. An upper bound $U$ must cover every sufficiently large optimum: for every $\eta>0$ there is an $M$ such that $r(I)\le U+\eta$ whenever $\operatorname{OPT}(I)\ge M$. For a lower bound $L$, for every $\eta>0$ and integer $M\ge1$ it suffices to exhibit a list with $\operatorname{OPT}(I)\ge M$ and $r(I)\ge L-\eta$. Experiments, a distribution-specific ratio, an absolute-ratio example with bounded optimum, or a certified interval wider than the stated tolerance are insufficient.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `a : ℝ`. Import `Definitions.Def_TCS500_Check_7381` and use `TCS500_Check_7381 a` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7381, Asymptotic random-order ratio of Best Fit bin packing. https://vaclavrozhon.github.io/atlas/index.html#TCS-7381
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Online.lean
--   Reference: Best Fit Bin Packing with Random Order Revisited Introduction and formal definitions of asymptotic versus absolute random-order ratio; published Algorithmica text also checked. https://arxiv.org/abs/2012.00511

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

def TCS500_Check_7381 (a : ℝ) : Prop :=
  Atlas500.GroupC.TCS7381 a


