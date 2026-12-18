-- Prove2me | Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility
-- name    : DaycareSiblings_RandomUtility
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:33.919739+00:00
-- url     : https://prove2.me/theorems/6d2ea71e-0e0f-5166-8d73-846688168924
-- title:
--   Standard Gumbel shocks and the standard bivariate normal law
-- statement:
--   A probability law $\mu$ on $\mathbb R$ is **unit-scale Type I extreme value** (standard Gumbel) if $\mu((-\infty,x])=\exp(-e^{-x})$ for every real $x$. A family of shocks $(\varepsilon_t)_{t\in T}$ is **i.i.d. standard Gumbel** if the $\varepsilon_t$ are measurable, mutually independent and each has this law. The random coefficient $\nu_f$ has the **standard bivariate normal law** $N(0,I_2)$, the product of two standard normal laws on $\mathbb R^2$; its density is $\phi$.
--
--   **Formalization Note.** Location $0$ and scale $1$ make $\gamma_E$, the Euler–Mascheroni constant, the mean of the law (Appendix D). The published `McFadden1974.RandomUtility.IsExtremeValue` is the same law. It could not be materialized in this workspace because the platform API returned HTTP 401, so the law is defined here.
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Section 5.1, p. 14–15

import Mathlib

/-!
# Shock laws of the random utility model

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Section 5.1 (pp. 13–15). The tuple shocks
`ε_{f,δ}` are "independently and identically distributed according to a Type I extreme-value
distribution with unit scale", i.e. the standard Gumbel law with distribution function
`exp(−e^{−x})` (location `0`, the law whose mean is the Euler–Mascheroni constant `γ_E`,
Appendix D). The household random coefficient is `ν_f ∼ N(0, I₂)`.
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- The **unit-scale Type I extreme-value (standard Gumbel) law**: a probability measure on `ℝ`
with distribution function `μ((−∞, x]) = exp(−e^{−x})` for every real `x`. -/
def IsStdGumbel (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ x : ℝ, μ (Set.Iic x) = ENNReal.ofReal (Real.exp (-Real.exp (-x)))

/-- A family of shocks `(ε_t)_{t ∈ T}` on `(Ω, P)` that is **i.i.d. standard Gumbel**: each `ε_t`
is a measurable real random variable with the standard Gumbel law, and the family is mutually
independent. -/
def IsIIDStdGumbel {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : T → Ω → ℝ) : Prop :=
  (∀ t, Measurable (ε t)) ∧ iIndepFun ε P ∧ ∀ t, IsStdGumbel (P.map (ε t))

/-- The **standard bivariate normal law** `N(0, I₂)` on `ℝ²` (coordinates indexed by `Fin 2`):
the product of two standard normal laws. Its density is `ϕ(ν)` in equation (2). -/
noncomputable def stdNormal2 : Measure (Fin 2 → ℝ) :=
  Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)

end DaycareSiblings


