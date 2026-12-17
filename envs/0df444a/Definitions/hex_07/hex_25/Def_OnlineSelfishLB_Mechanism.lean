-- Prove2me | Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism
-- name    : OnlineSelfishLB_Mechanism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:50.530486+00:00
-- url     : https://prove2.me/theorems/0725b027-7099-57be-95c4-6ea9f8525d7d
-- title:
--   Randomized online mechanisms; machine-side and job-side truthfulness, implementability and monotonicity (Definitions 1, 2)
-- statement:
--   Machines report speeds $b$ once; jobs $0,1,\dots$ arrive online.
--
--   1. A **randomized online algorithm** gives, for job $j$, the law $x_{\cdot j}$ of its machine as a function of the reported speeds, the reported sizes of jobs $0,\dots,j$ and the machines of the earlier jobs; it cannot see later jobs. It is **valid** if these laws are probability vectors on positive reports. A **job fee** $Q_j$ (charged on arrival, from the same information) and **machine payments** $P_i$ (after the last job, from all reports) complete a mechanism; risk-neutral agents care only about expectations, so fees and payments are expected values.
--   2. The run's law is the product of the conditional laws; $E[L_i]$, expectations and probabilities are finite sums.
--   3. **Machine-side truthful**: for every positive size sequence, every positive report of the other machines, machine $i$ with true speed $s_i$ maximizes $E[P_i]-E[L_i]/s_i$ by reporting $s_i$.
--   4. **Job-side truthful**: given its state (reported speeds, earlier reports and outcomes, hence current completion times $C_i^{(j)}$), job $j$ with true size $t$ minimizes $\sum_i x_{ij}(p)(C_i^{(j)}+t/b_i)+Q_j(p)$ by reporting $p=t$ (all positive).
--   5. **Implementable**: some payments (machine side) / fees (job side) make the algorithm truthful.
--   6. **Definition 1** (machine-side monotone): raising one machine's reported speed does not decrease its expected load. **Definition 2** (job-side monotone): $\sum_i x_{ij}(p)/b_i$ is non-increasing in the job's reported size $p$.
--
--   **Formalization Note** Job-side quantities use the reported speeds (the true ones under two-sided truthfulness). Job-side truthfulness and monotonicity quantify over every history, including histories of probability zero.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Section 2, pp. 4–5; Appendix D, p. 34

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model

namespace OnlineSelfishLB

/-!
# Randomized online mechanisms for two-sided selfish scheduling; truthfulness and monotonicity

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Section 2, pp. 4–5
(model; machine-side and job-side truthfulness, implementability; Definitions 1 and 2) and
Appendix D, pp. 33–34 (the job's expected cost).

**Formalization Note.**
* **Online algorithm.** Machines report speeds `b : Fin m → ℝ` once; jobs `0, 1, …` arrive one at
  a time. `A.alloc b j pre past i` is the probability that job `j` (0-based) is placed on machine
  `i`, given the reported speeds, the reported sizes `pre : Fin (j+1) → ℝ` of jobs `0, …, j` (job
  `j`'s own report last) and the machines `past : Fin j → Fin m` the earlier jobs were placed on.
  It cannot depend on later jobs: that is online-ness, enforced by the type.
* **Fees and payments.** A job fee `fee b j pre past` is the (expected) fee job `j` is charged on
  arrival, from the same information; a machine payment `pay b n p i` is the (expected) payment to
  machine `i` after the last of the `n` jobs (sizes `p`). Agents are risk-neutral (p. 3, footnote
  6), so only expectations enter the utilities, and a randomized fee or payment is represented by
  its expectation.
* **Law of the run.** `outcomeProb A b p ω = ∏_j A.alloc b j (p_0..p_j) (ω_0..ω_{j-1}) (ω_j)`;
  `expLoad`, `expObj`, `probEvent` are the expected load of a machine, the expectation of a
  function of the outcome and the probability of an event, as finite sums.
* **Machine side** (p. 5). Machine `i` with true speed `σ` has utility `P_i − C_i = pay_i −
  E[L_i]/σ` (p. 4). `MachineTruthful A pay`: for every number `n` of jobs, every positive
  size sequence (the machine may know all of it), every positive report profile `b` of the
  machines (`b i` being machine `i`'s true speed) and every positive misreport `σ'` of machine `i`,
  reporting `b i` gives at least the utility of reporting `σ'`.
* **Job side** (p. 5, p. 34). Job `j` with true size `t` sees the reported speeds, the earlier
  reports `pre : Fin j → ℝ` and the earlier outcomes `past`, hence the current completion time
  `C_i^(j) = (∑_{k < j, past k = i} pre k) / b_i` of every machine; if it reports `p` its expected
  cost is `∑_i x_i(p) (C_i^(j) + t / b_i) + Q_j(p)`, where `x_i(p)` is its allocation and `Q_j(p)`
  its fee. `JobTruthful A fee`: for every such state and all positive `t`, `p`, reporting `t`
  costs at most as much as reporting `p`. States with probability zero are included (the paper
  quantifies over "the current load of every machine"). Completion times use the reported speeds,
  which are the true ones when the machines are truthful (two-sided truthfulness).
* **Implementable** (p. 5): some payments (machine side) / fees (job side) make the algorithm
  truthful. **Monotone** (Definitions 1, 2): raising one machine's reported speed, all else fixed,
  does not decrease its expected load; raising a job's reported size, all else fixed, does not
  increase its expected unit processing time `∑_i x_ij / b_i`.
* `IsValid A`: on positive reports every allocation is a probability vector.
-/

open Finset

/-- A randomized online algorithm on `m` related machines: `alloc b j pre past` is the law of the
machine of job `j` given the reported speeds `b`, the reported sizes `pre` of jobs `0, …, j` and the
machines `past` of jobs `0, …, j - 1` (p. 4). -/
structure OnlineAlg (m : ℕ) where
  /-- Probability that job `j` is placed on machine `i`. -/
  alloc : (Fin m → ℝ) → (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin j → Fin m) → Fin m → ℝ

/-- A job fee rule: the expected fee `Q_j` charged to job `j` on arrival (p. 4). -/
abbrev JobFee (m : ℕ) : Type :=
  (Fin m → ℝ) → (j : ℕ) → (Fin (j + 1) → ℝ) → (Fin j → Fin m) → ℝ

/-- A machine payment rule: the expected payment `P_i` to machine `i` after the last of the `n`
jobs (p. 4). -/
abbrev MachinePay (m : ℕ) : Type :=
  (Fin m → ℝ) → (n : ℕ) → (Fin n → ℝ) → Fin m → ℝ

/-- A randomized online mechanism: an online algorithm, job fees and machine payments. -/
structure Mechanism (m : ℕ) where
  /-- The allocation algorithm. -/
  alg : OnlineAlg m
  /-- The job fees. -/
  fee : JobFee m
  /-- The machine payments. -/
  pay : MachinePay m

/-- On positive reports every allocation of `A` is a probability vector. -/
def IsValid {m : ℕ} (A : OnlineAlg m) : Prop :=
  ∀ b : Fin m → ℝ, (∀ i, 0 < b i) → ∀ (j : ℕ) (pre : Fin (j + 1) → ℝ) (past : Fin j → Fin m),
    (∀ k, 0 < pre k) → (∀ i, 0 ≤ A.alloc b j pre past i) ∧ ∑ i, A.alloc b j pre past i = 1

/-- The reported sizes of jobs `0, …, j` of a sequence `p`. -/
def prefixOf {n : ℕ} (p : Fin n → ℝ) (j : Fin n) : Fin (j.val + 1) → ℝ :=
  fun k => p ⟨k.val, Nat.lt_of_lt_of_le k.isLt j.isLt⟩

/-- The machines of jobs `0, …, j - 1` in the outcome `ω`. -/
def pastOf {m n : ℕ} (ω : Fin n → Fin m) (j : Fin n) : Fin j.val → Fin m :=
  fun k => ω ⟨k.val, lt_trans k.isLt j.isLt⟩

/-- Probability of the outcome `ω` (job `j` on machine `ω j`) when `A` runs on reported speeds `b`
and sizes `p`: the product of the conditional allocation probabilities. -/
def outcomeProb {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ)
    (ω : Fin n → Fin m) : ℝ :=
  ∏ j, A.alloc b j.val (prefixOf p j) (pastOf ω j) (ω j)

/-- Expected load `E[L_i]` of machine `i`. -/
def expLoad {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ ω, outcomeProb A b p ω * load p ω i

/-- Expectation of a function `f` of the outcome. -/
def expObj {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ)
    (f : (Fin n → Fin m) → ℝ) : ℝ :=
  ∑ ω, outcomeProb A b p ω * f ω

open Classical in
/-- Probability of an event `E` of the outcome. -/
noncomputable def probEvent {m n : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (p : Fin n → ℝ)
    (E : (Fin n → Fin m) → Prop) : ℝ :=
  ∑ ω ∈ univ.filter E, outcomeProb A b p ω

/-- Expected utility `E[P_i − L_i/σ]` of machine `i` with true speed `σ` when the reported speeds
are `b` and the job sizes `p` (p. 4). -/
noncomputable def machineUtility {m n : ℕ} (A : OnlineAlg m) (pay : MachinePay m)
    (b : Fin m → ℝ) (p : Fin n → ℝ) (i : Fin m) (σ : ℝ) : ℝ :=
  pay b n p i - expLoad A b p i / σ

/-- Machine-side truthful (p. 5): for every machine, reporting its true speed maximizes its
expected utility, for every positive report of the others and every positive size sequence. -/
def MachineTruthful {m : ℕ} (A : OnlineAlg m) (pay : MachinePay m) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) → ∀ b : Fin m → ℝ, (∀ i, 0 < b i) →
    ∀ (i : Fin m) (σ' : ℝ), 0 < σ' →
      machineUtility A pay (Function.update b i σ') p i (b i) ≤ machineUtility A pay b p i (b i)

/-- Machine-side implementable (p. 5): some machine payments make `A` machine-side truthful. -/
def MachineImplementable {m : ℕ} (A : OnlineAlg m) : Prop :=
  ∃ pay : MachinePay m, MachineTruthful A pay

/-- Definition 1 (machine-side monotone, p. 5): unilaterally increasing a machine's (positive)
reported speed does not decrease its expected load. -/
def MachineMonotone {m : ℕ} (A : OnlineAlg m) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 < p j) → ∀ b : Fin m → ℝ, (∀ i, 0 < b i) →
    ∀ (i : Fin m) (σ σ' : ℝ), 0 < σ → σ ≤ σ' →
      expLoad A (Function.update b i σ) p i ≤ expLoad A (Function.update b i σ') p i

/-- The current completion time `C_i^(j) = (∑_{k<j, past k = i} pre k) / b_i` of machine `i` at
the arrival of job `j`, from the earlier reports `pre` and outcomes `past`. -/
noncomputable def curCompletion {m j : ℕ} (b : Fin m → ℝ) (pre : Fin j → ℝ)
    (past : Fin j → Fin m) (i : Fin m) : ℝ :=
  (∑ k ∈ univ.filter (fun k => past k = i), pre k) / b i

/-- The expected cost `∑_i x_i(p)(C_i^(j) + t/b_i) + Q_j(p)` of job `j` with true size `t` that
reports `p`, given reported speeds `b`, earlier reports `pre` and earlier outcomes `past`
(p. 4; p. 34). -/
noncomputable def jobCost {m : ℕ} (A : OnlineAlg m) (fee : JobFee m) (b : Fin m → ℝ) (j : ℕ)
    (pre : Fin j → ℝ) (past : Fin j → Fin m) (t p : ℝ) : ℝ :=
  (∑ i, A.alloc b j (Fin.snoc pre p) past i * (curCompletion b pre past i + t / b i)) +
    fee b j (Fin.snoc pre p) past

/-- Job-side truthful (p. 5): given the state at its arrival, every job minimizes its expected
cost by reporting its true size. -/
def JobTruthful {m : ℕ} (A : OnlineAlg m) (fee : JobFee m) : Prop :=
  ∀ b : Fin m → ℝ, (∀ i, 0 < b i) → ∀ (j : ℕ) (pre : Fin j → ℝ), (∀ k, 0 < pre k) →
    ∀ (past : Fin j → Fin m) (t p : ℝ), 0 < t → 0 < p →
      jobCost A fee b j pre past t t ≤ jobCost A fee b j pre past t p

/-- Job-side implementable (p. 5): some job fees make `A` job-side truthful. -/
def JobImplementable {m : ℕ} (A : OnlineAlg m) : Prop :=
  ∃ fee : JobFee m, JobTruthful A fee

/-- The expected unit processing time `∑_i x_ij(p) / b_i` of job `j` when it reports `p`
(Definition 2, p. 5). -/
noncomputable def unitTime {m : ℕ} (A : OnlineAlg m) (b : Fin m → ℝ) (j : ℕ)
    (pre : Fin j → ℝ) (past : Fin j → Fin m) (p : ℝ) : ℝ :=
  ∑ i, A.alloc b j (Fin.snoc pre p) past i / b i

/-- Definition 2 (job-side monotone, p. 5): for each job, the expected unit processing time is
non-increasing in its (positive) reported size, all else fixed. -/
def JobMonotone {m : ℕ} (A : OnlineAlg m) : Prop :=
  ∀ b : Fin m → ℝ, (∀ i, 0 < b i) → ∀ (j : ℕ) (pre : Fin j → ℝ), (∀ k, 0 < pre k) →
    ∀ (past : Fin j → Fin m) (p p' : ℝ), 0 < p → p ≤ p' →
      unitTime A b j pre past p' ≤ unitTime A b j pre past p

end OnlineSelfishLB


