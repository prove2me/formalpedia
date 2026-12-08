-- Prove2me | Definitions.hex_3d.hex_88.Def_TCS500_Check_0056
-- name    : TCS500_Check_0056
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:34.768478+00:00
-- url     : https://prove2.me/theorems/3d88c2a6-9fca-54d1-857b-6a218ab5b02b
-- title:
--   TCS-0056 · Universal maximin-share approximation for additive goods
-- statement:
--   Determine the universal maximin-share approximation constant for additive indivisible goods,
--
--   $$
--   \alpha_{\mathrm{MMS}}=\sup\bigl\{\alpha\in[0,1]:\ \forall n\ge1\ \forall m\ge0\ \forall v\in\mathbb R_{\ge0}^{n\times m}\ \exists(A_1,\ldots,A_n)\in\Pi_n([m])\ \forall i\in[n],\ v_i(A_i)\ge\alpha\,\mu_i(v)\bigr\}.
--   $$
--
--    Here $n,m$ range over integers, $v_i(S)=\sum_{g\in S}v_{ig}$, and $\mu_i(v)=\max_{(P_1,\ldots,P_n)\in\Pi_n([m])}\min_{j\in[n]}v_i(P_j)$. The benchmark asks for this one dimensionless constant with absolute error at most $1/100$, together with a complete Lean-checked proof of the error bound.
--
--   ### Definitions and conventions
--
--   Write $[m]=\{1,\ldots,m\}$, with $[0]=\varnothing$. The set $\Pi_n([m])$ consists of ordered $n$-tuples of pairwise disjoint subsets whose union is all of $[m]$; empty bundles are allowed. Each item belongs to exactly one agent, with no splitting, sharing, disposal, payments or externalities. Each entry $v_{ig}$ is an arbitrary finite nonnegative real value, and values of bundles are additive. Every agent has the same entitlement; the number of agents determining each maximin share is the original $n$. The partition maximizing $\mu_i(v)$ is chosen separately for each agent using that agent’s valuations. Its maximum exists because there are finitely many partitions. If $\mu_i(v)=0$, the corresponding approximation requirement is simply $v_i(A_i)\ge0$; no ratio with a zero denominator is taken. Valuations need not be identical, normalized, strictly positive or drawn from a finite value set. The allocation may depend on the entire instance. No runtime bound, incentive condition, randomness model or finite encoding of the real entries is imposed, because the target concerns mathematical existence rather than efficient computation. The supremum is well-defined in $[0,1]$, since the feasible set contains zero. The question covers all finite agent and item counts simultaneously, rather than the best guarantee for any one fixed $n$.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real number $a$, or an unambiguous mathematical specification of one, and a complete mathematically correct proof checked in Lean that $|a-\alpha_{\mathrm{MMS}}|\le1/100$, using exactly the universal domain and maximin-share definition above. A proved interval $[L,U]$ containing $\alpha_{\mathrm{MMS}}$ with $U-L\le1/50$ qualifies via its midpoint. One-sided guarantees, counterexamples without a matching sufficiently close lower bound, empirical searches, or results only for a fixed number of agents do not meet the criterion. Determination of the exact supremum is welcome but not required; the submitted approximation need not itself be a universally attainable allocation ratio. The existing gap between $7/9$ and $39/40$ is wider than the permitted interval.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `q : ℝ`. Import `Definitions.Def_TCS500_Check_0056` and use `TCS500_Check_0056 q` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-0056, Universal maximin-share approximation for additive goods. https://vaclavrozhon.github.io/atlas/index.html#TCS-0056
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Games.lean
--   Reference: Best α for α-MMS existence Problem 4, posted 15 January 2026; question and linked additive-goods results https://tcsopenproblems.com/problem/4

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

def TCS500_Check_0056 (q : ℝ) : Prop :=
  TCS500.Full.D.maximin q


