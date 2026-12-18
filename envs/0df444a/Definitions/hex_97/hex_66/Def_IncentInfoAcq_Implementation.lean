-- Prove2me | Definitions.hex_97.hex_66.Def_IncentInfoAcq_Implementation
-- name    : IncentInfoAcq_Implementation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:44.592489+00:00
-- url     : https://prove2.me/theorems/9766d502-2780-524e-b57c-e8592bfc8a73
-- title:
--   Problem (5): Assumption 1, feasibility, implementability, $C(\bar\lambda)$, optimality for a target, $G$ and $H$
-- statement:
--   **Assumption 1.** $c \in \mathcal C = \{c \in C^1([0,\infty)) : c(0) = 0,\ c \text{ nondecreasing and convex}\}$.
--
--   A transfer $t$ is **feasible for problem (5)** at the target $\bar\lambda$ if $0 \le t \le 1$ (admissible), $\bar\lambda \in \arg\max_{\mu \ge 0} E(\mu;t) - c(\mu)$ (IC) and $E(\bar\lambda;t) - c(\bar\lambda) \ge 0$ (IR). The target is **implementable** if a feasible transfer exists; $C(\bar\lambda)$ is the infimum of $E(\bar\lambda;t)$ over feasible $t$, $+\infty$ if there is none. A transfer is **optimal for $\bar\lambda$** if it solves (5) and induces truthful reporting at $\bar\lambda$. Finally $G(z) = 2\Phi(z) - 1$ and $H(z) = 2z\varphi(z)$ (eq. (7)).
--
--   **Formalization Note** $C(\bar\lambda)$ is computed in $\overline{\mathbb R}$, so the empty infimum is $+\infty$.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §6, pp. 25–26; Assumption 1, p. 26; eq. (7), p. 29

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem

namespace IncentInfoAcq

/-- **Assumption 1** (arXiv:2410.13978v5, §6, p. 26): the cost function belongs to
`C = {c ∈ C¹([0, ∞)) : c(0) = 0, c nondecreasing and convex}`.

**Formalization Note** `c : ℝ → ℝ` is only used on `[0, ∞)`; `ContDiffOn ℝ 1 c (Set.Ici 0)` is
continuous differentiability on the closed half-line (one-sided at `0`). -/
def CostClassC (c : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 c (Set.Ici 0) ∧ c 0 = 0 ∧ MonotoneOn c (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) c

/-- `t` is **feasible for problem (5)** at the target `λ̄` (arXiv:2410.13978v5, §6, p. 26):
`0 ≤ t ≤ 1` (admissible), IC `λ̄ ∈ argmax E(·; t) − c(·)` (membership, footnote 24), and IR
`E(λ̄; t) − c(λ̄) ≥ 0`. -/
def FeasibleFor5 (ϕ c : ℝ → ℝ) (lbar : ℝ) (t : ℝ → ℝ) : Prop :=
  IsAdmissible t ∧ IsBestPrecision (fun lam => E ϕ lam t) c lbar ∧ 0 ≤ E ϕ lbar t - c lbar

/-- The target `λ̄` is **implementable** (arXiv:2410.13978v5, §6, p. 26): problem (5) has a
feasible transfer. -/
def Implementable (ϕ c : ℝ → ℝ) (lbar : ℝ) : Prop :=
  ∃ t, FeasibleFor5 ϕ c lbar t

/-- `C(λ̄)`, the **infimum in problem (5)** (arXiv:2410.13978v5, §6, p. 26), with `C(λ̄) = +∞` when
the target is not implementable.

**Formalization Note** Computed in `EReal`, so the infimum over the empty set is `⊤ = +∞`. -/
noncomputable def minExpectedTransfer (ϕ c : ℝ → ℝ) (lbar : ℝ) : EReal :=
  sInf ((fun t => ((E ϕ lbar t : ℝ) : EReal)) '' {t | FeasibleFor5 ϕ c lbar t})

/-- `t` is an **optimal transfer for the target `λ̄`** (arXiv:2410.13978v5, §6, p. 26): it solves
the relaxed problem (5) — feasible with the least expected transfer `E(λ̄; t)` among feasible
transfers — and induces truthful reporting at `λ̄`. -/
def IsOptimalForTarget (ϕ c : ℝ → ℝ) (lbar : ℝ) (t : ℝ → ℝ) : Prop :=
  FeasibleFor5 ϕ c lbar t ∧ (∀ t', FeasibleFor5 ϕ c lbar t' → E ϕ lbar t ≤ E ϕ lbar t') ∧
    IsTruthful ϕ lbar t

/-- `G(z) = 2Φ(z) − 1` (arXiv:2410.13978v5, eq. (7), p. 29): the expected transfer under a cutoff
with standardized radius `z`. -/
noncomputable def Gfun (ϕ : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * cdf ϕ z - 1

/-- `H(z) = 2 z ϕ(z)` (arXiv:2410.13978v5, eq. (7), p. 29): the marginal incentive for precision of
a cutoff with standardized radius `z`. -/
noncomputable def Hfun (ϕ : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * z * ϕ z

end IncentInfoAcq


