-- Prove2me | Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
-- name    : IncentInfoAcq_AgentProblem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.925485+00:00
-- url     : https://prove2.me/theorems/9fb1eb3e-c237-5cb6-9551-7b18ae42073b
-- title:
--   Agent's problem: optimal precision, $\pi(t)\ge 0$, $\lambda(t)$, well-posedness, optimal transfer, $\hat\lambda(t)$
-- statement:
--   For an expected-transfer function $F$ and a cost $c$, $\lambda$ is an **optimal precision** if $\lambda \ge 0$ and $F(\mu) - c(\mu) \le F(\lambda) - c(\lambda)$ for all $\mu \ge 0$ (IC of problem (1)). The agent **participates** if the maximum $\pi = \max_\lambda F(\lambda) - c(\lambda)$ is attained and $\ge 0$ (IR). His **choice of precision** is
--   $$\lambda = \begin{cases}\max[\arg\max_\lambda F(\lambda) - c(\lambda)] & \text{if } \pi \ge 0,\\ 0 & \text{otherwise.}\end{cases}$$
--   In the baseline $F = E(\cdot;t)$ gives $\lambda(t)$ and $\pi(t)$ (for a cutoff, $\lambda(d)$, $\pi(d)$); $F = \hat E(\cdot;t)$ gives $\hat\lambda(t)$. The cost $c$ makes the problem **well posed** if for every admissible $t$ the argmax has a largest element (the presupposition of footnote 18).
--
--   A transfer $t$ is **optimal** if it solves problem (1) — maximize $\lambda$ subject to $0 \le t \le 1$, IC and IR, i.e. $\lambda(t') \le \lambda(t)$ for every admissible $t'$ — and induces truthful reporting at $\lambda(t)$.
--
--   **Formalization Note** $\lambda = 0$ also when the argmax has no largest element; every statement using $\lambda(t)$ assumes well-posedness. When no transfer induces positive precision every transfer satisfies the maximality clause (footnote 26).
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, problem (1), p. 11; p. 12, footnote 18; p. 15; Appendix C, p. 43

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer

namespace IncentInfoAcq

/-- `λ` is an **optimal precision** for the agent whose expected transfer at precision `μ` is
`F μ` and whose cost is `c` (arXiv:2410.13978v5, constraint IC of problem (1), p. 11):
`λ ∈ argmax_{μ ≥ 0} F(μ) − c(μ)`, precisions ranging over `[0, ∞)`. -/
def IsBestPrecision (F c : ℝ → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ μ, 0 ≤ μ → F μ - c μ ≤ F lam - c lam

/-- The agent's problem has a **largest optimal precision** (arXiv:2410.13978v5, footnote 18, p. 12,
and the definition of `λ(t)`, p. 15): `max[argmax_{μ ≥ 0} F(μ) − c(μ)]` exists. -/
def WellPosedFor (F c : ℝ → ℝ) : Prop :=
  ∃ lam, IsGreatest {μ | IsBestPrecision F c μ} lam

/-- The agent **participates** (arXiv:2410.13978v5, constraint IR, p. 11, and `π(t) ≥ 0`, p. 15):
the maximal net payoff `π = max_{μ ≥ 0} F(μ) − c(μ)` is attained and nonnegative. -/
def ParticipatesFor (F c : ℝ → ℝ) : Prop :=
  ∃ lam, IsBestPrecision F c lam ∧ 0 ≤ F lam - c lam

/-- The agent's **choice of precision** (arXiv:2410.13978v5, p. 15):
`λ = max[argmax_μ F(μ) − c(μ)]` if `π ≥ 0`, and `0` otherwise.

**Formalization Note** The value is `0` also when the argmax has no largest element; every result
that uses it assumes `WellPosedFor` (the paper's presupposition, footnote 18), under which the
largest maximizer exists and `π ≥ 0` is `ParticipatesFor`. -/
noncomputable def precisionOf (F c : ℝ → ℝ) : ℝ := by
  classical
  exact if h : ∃ lam, IsGreatest {μ | IsBestPrecision F c μ} lam ∧ 0 ≤ F lam - c lam
    then Classical.choose h else 0

/-- `λ(t)`: the precision the agent chooses under transfer `t` in the baseline model
(arXiv:2410.13978v5, p. 15), from `E(·; t)` and the cost `c`. For a cutoff transfer this is `λ(d)`. -/
noncomputable def inducedPrecision (ϕ c t : ℝ → ℝ) : ℝ :=
  precisionOf (fun lam => E ϕ lam t) c

/-- `π(t) ≥ 0` in the baseline model (arXiv:2410.13978v5, p. 15): the agent accepts transfer `t`. -/
def Participates (ϕ c t : ℝ → ℝ) : Prop :=
  ParticipatesFor (fun lam => E ϕ lam t) c

/-- The cost `c` makes the agent's problem **well posed** (arXiv:2410.13978v5, footnote 18, p. 12):
for every admissible transfer `t`, `argmax_{λ ≥ 0} E(λ; t) − c(λ)` has a largest element.

**Formalization Note** This is the presupposition under which `λ(t) = max[argmax …]` (p. 15) is
defined; footnote 18 gives two sufficient conditions (a compact precision set,
`lim_{λ→∞} c(λ) > 1`). -/
def WellPosed (ϕ c : ℝ → ℝ) : Prop :=
  ∀ t, IsAdmissible t → WellPosedFor (fun lam => E ϕ lam t) c

/-- An **optimal transfer** (arXiv:2410.13978v5, §3, p. 12): `t` solves problem (1) — it maximizes
the induced precision `λ(t)` among all admissible transfers — and induces truthful reporting.

**Formalization Note** Problem (1) maximizes `λ` subject to IC and IR; with the principal's
tie-break `λ(t) = max argmax` (p. 15), this is `λ(t′) ≤ λ(t)` for every admissible `t′`. When no
transfer induces a positive precision every transfer satisfies this, which is the convention of
footnote 26 (p. 45). Truthful reporting is required at the induced precision `λ(t)`. -/
def IsOptimal (ϕ c t : ℝ → ℝ) : Prop :=
  IsAdmissible t ∧ (∀ t', IsAdmissible t' → inducedPrecision ϕ c t' ≤ inducedPrecision ϕ c t) ∧
    IsTruthful ϕ (inducedPrecision ϕ c t) t

/-- `λ̂(t)`: the precision the agent chooses when he has to report truthfully
(arXiv:2410.13978v5, Appendix C, p. 43): `max[argmax Ê(·; t) − c(·)]` if `max Ê(·; t) − c(·) ≥ 0`,
else `0`. -/
noncomputable def inducedPrecisionHat (ϕ c t : ℝ → ℝ) : ℝ :=
  precisionOf (fun lam => Ehat ϕ lam t) c

/-- The truthful-report problem is well posed for `c` (the presupposition of `λ̂`, p. 43): for every
admissible `t`, `argmax_{λ ≥ 0} Ê(λ; t) − c(λ)` has a largest element. -/
def WellPosedHat (ϕ c : ℝ → ℝ) : Prop :=
  ∀ t, IsAdmissible t → WellPosedFor (fun lam => Ehat ϕ lam t) c

end IncentInfoAcq


