-- Prove2me | Definitions.hex_87.hex_03.Def_OnlineSelfishLB_Payments
-- name    : OnlineSelfishLB_Payments
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:36:33.643257+00:00
-- url     : https://prove2.me/theorems/8703d76d-a060-576f-8e4e-0a30673bd006
-- title:
--   Archer–Tardos payments and Myerson fees of an online algorithm
-- statement:
--   Two payment rules attached to a randomized online algorithm $A$ on $m$ related machines.
--
--   1. **Archer–Tardos machine payments.** Fix the reported speeds $b$, the job sizes $p$ and a machine $i$. Let $L(u)$ be the expected load of machine $i$ when it reports speed $1/u$ and every other report is unchanged. With $c = 1/b_i$, machine $i$ is paid
--   $$
--   P_i \;=\; c\,L(c) \;-\; \int_1^{c} L(u)\,du .
--   $$
--
--   2. **Myerson job fees.** When job $j$ arrives with reported size $p$, let $C_i^{(j)}$ be the current completion time of machine $i$, $x_{ij}(t)$ the probability that the job is placed on machine $i$ if it reports $t$, and $u(t)=\sum_i x_{ij}(t)/b_i$ its expected unit processing time. The job is charged
--   $$
--   Q_j(p) \;=\; -\sum_i C_i^{(j)}\,x_{ij}(p) \;-\; p\,u(p) \;+\; \int_0^{p} u(t)\,dt .
--   $$
--
--   These are the payments of Lemma 1 (Archer–Tardos) and the fees of Lemma 18 of the source, with the free constants fixed: the lower limit $1$ of the payment integral, and $Q_j(0) = -\sum_i C_i^{(j)} x_{ij}(0)$ for the fee. A machine-side monotone algorithm is machine-side truthful with $P$, and a valid job-side monotone algorithm is job-side truthful with $Q$.
--
--   **Formalization Note.** `atLoad A b p i u` is $L(u)$. In `myersonFee A b j pre' past`, the job's own report is the last entry of `pre'` and the earlier reports are `Fin.init pre'`.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3: Lemma 1 (p. 5, Archer-Tardos payments) and Lemma 18 (Appendix D, p. 34, job fees)

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-!
# Archer–Tardos machine payments and Myerson job fees of an online algorithm

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Lemma 1 (p. 5, the
Archer–Tardos payments, [5]) and Lemma 18 (Appendix D, p. 34, the fee formula with `Q_j(0)`
chosen so that the fee is `0` at size `0`).

**Formalization Note.**
* `atPay A b n p i` is the Archer–Tardos payment written in the cost-per-unit variable
  `u = 1/β`: with `L(u)` the expected load of machine `i` when it reports `1/u` (all other reports
  fixed), the payment for the report `b_i` is `c L(c) − ∫_1^c L(u) du`, `c = 1/b_i`. The lower
  limit `1` is a normalization (any fixed limit gives the same incentives).
* `myersonFee A b j pre' past` is the fee of Lemma 18 for job `j` whose reports (jobs `0, …, j`)
  are `pre'`: its own size `p` is the last entry and the earlier reports `pre` the others;
  `Q_j(p) = −∑_i C_i^{(j)} x_ij(p) − p ∑_i x_ij(p)/b_i + ∫_0^p ∑_i x_ij(t)/b_i dt`.
-/

/-- The expected load of machine `i` when it reports speed `1/u` (others fixed). -/
noncomputable def atLoad {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ)
    (i : Fin m) (u : ℝ) : ℝ :=
  expLoad A (Function.update b i (1 / u)) p i

/-- Archer–Tardos payments: `P_i = c L(c) − ∫_1^c L(u) du` with `c = 1/b_i`. -/
noncomputable def atPay {m : ℕ} (A : OnlineAlg m) : MachinePay m :=
  fun b _n p i =>
    (1 / b i) * atLoad A b p i (1 / b i) - ∫ u in (1 : ℝ)..(1 / b i), atLoad A b p i u

/-- Myerson fees (Lemma 18 with `Q_j(0)` normalized): for the reports `pre'` of jobs `0, …, j`,
`Q_j(p) = −∑_i C_i^{(j)} x_ij(p) − p u(p) + ∫_0^p u(t) dt`, `u(t) = ∑_i x_ij(t)/b_i`. -/
noncomputable def myersonFee {m : ℕ} (A : OnlineAlg m) : JobFee m :=
  fun b j pre' past =>
    (0 : ℝ) - (∑ i, curCompletion b (Fin.init pre') past i *
        A.alloc b j (Fin.snoc (Fin.init pre') (pre' (Fin.last j))) past i) -
      pre' (Fin.last j) * unitTime A b j (Fin.init pre') past (pre' (Fin.last j)) +
      ∫ t in (0 : ℝ)..(pre' (Fin.last j)), unitTime A b j (Fin.init pre') past t

end OnlineSelfishLB


