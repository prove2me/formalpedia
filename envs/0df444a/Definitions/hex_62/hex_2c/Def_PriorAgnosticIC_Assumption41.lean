-- Prove2me | Definitions.hex_62.hex_2c.Def_PriorAgnosticIC_Assumption41
-- name    : PriorAgnosticIC_Assumption41
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:27.818372+00:00
-- url     : https://prove2.me/theorems/622cfa3b-3c81-5d2d-9af8-f399fce1841d
-- title:
--   Assumptions 4.1 and 4.2 — explorability gap and slowly moving means
-- statement:
--   $\mathrm{gap}_{\mu,\mathcal D}(a)=\min_{b\ne a}\sum_t\mathcal D(t)(\mu_{t,a}-\mu_{t,b})$ ($+\infty$ when $a$ is the only action). Assumption 4.1 with $(\alpha,\Delta)$: $\mathcal P(\mathrm{gap}_{\mu,\mathcal D}(a)\ge\Delta)\ge\alpha$ for every action $a$. Assumption 4.2 with $\rho$: almost every $\mu\sim\mathcal P$ satisfies $\|\mu_{t+1}-\mu_t\|_\infty\le\rho$ for all consecutive rounds.
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Assumptions 4.1-4.2, pp. 9-10 (PDF 9-10)

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace PriorAgnosticIC

/-- The **gap** `gap_{μ,D}(a) = min_{b ≠ a} E_{t∼D}[µ_{t,a} − µ_{t,b}]
= min_{b ≠ a} Σ_t D(t) (µ_{t,a} − µ_{t,b})`, valued in `WithTop ℝ`; it is `+∞` (the empty minimum)
when `a` is the only action.

arXiv:2602.20465v1, Assumption 4.1, p. 9 (PDF 9). -/
noncomputable def gap {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ} (D : Fin T → ℝ)
    (μ : Fin T → A → ℝ) (a : A) : WithTop ℝ :=
  (Finset.univ.erase a).inf (fun b => ((∑ t, D t * (μ t a - μ t b) : ℝ) : WithTop ℝ))

/-- **Assumption 4.1** with parameters `(α, Δ)`: for every action `a`,
`π_a = P_{µ∼P}(gap_{µ,D}(a) ≥ Δ) ≥ α`.

arXiv:2602.20465v1, Assumption 4.1, p. 9 (PDF 9) (the parameters satisfy `α, Δ > 0`, which
the theorems bind separately). -/
def Assumption41 {A : Type*} [Fintype A] [DecidableEq A] {T : ℕ}
    (P : Measure (Fin T → A → ℝ)) (D : Fin T → ℝ) (α Δ : ℝ) : Prop :=
  ∀ a : A, α ≤ P.real {μ | (Δ : WithTop ℝ) ≤ gap D μ a}

/-- A mean sequence is **`ρ`-slow**: `‖µ_{t+1} − µ_t‖_∞ ≤ ρ` for every pair of consecutive
rounds. -/
def IsRhoSlow {A : Type*} {T : ℕ} (μ : Fin T → A → ℝ) (ρ : ℝ) : Prop :=
  ∀ t s : Fin T, (s : ℕ) = (t : ℕ) + 1 → ∀ a, |μ s a - μ t a| ≤ ρ

/-- **Assumption 4.2** with parameter `ρ`: every realization `µ ∼ P` (almost surely) is `ρ`-slow.

arXiv:2602.20465v1, Assumption 4.2, p. 10 (PDF 10).

**Formalization Note.** "for each realization µ ∼ P in the support of P" is encoded as
"P-almost surely"; the `ρ`-slow set is closed, so the two agree. -/
def Assumption42 {A : Type*} {T : ℕ} (P : Measure (Fin T → A → ℝ)) (ρ : ℝ) : Prop :=
  ∀ᵐ μ ∂P, IsRhoSlow μ ρ

end PriorAgnosticIC


