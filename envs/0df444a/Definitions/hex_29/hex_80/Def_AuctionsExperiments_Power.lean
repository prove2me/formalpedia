-- Prove2me | Definitions.hex_29.hex_80.Def_AuctionsExperiments_Power
-- name    : AuctionsExperiments_Power
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:56.766424+00:00
-- url     : https://prove2.me/theorems/2980ab13-d12a-5b8f-bbe7-432cb37df9a0
-- title:
--   Appendix A.13.1, p. 40 — the power-distribution environment
-- statement:
--   The power distribution $F(v)=(v/\alpha)^\beta$ on $[0,\alpha]$ ($\alpha,\beta>0$) has the density $(\beta/\alpha)(v/\alpha)^{\beta-1}$ on $(0,\alpha)$. A value family is the **power family** with parameters $\alpha_\theta,\beta_\theta>0$ if for every $\theta\in\Theta$ its support is $[0,\alpha_\theta)$ and its density is this power density, with $\alpha_\theta$ and $\beta_\theta$ increasing in $\theta$.
-- source:
--   arXiv:2609.21168v1, Appendix A.13.1, p. 40

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open Set

noncomputable section

namespace AuctionsExperiments

/-! The power-distribution environment (Appendix A.13.1, p. 40, of arXiv:2609.21168v1). -/

/-- The density of the power distribution `F(v) = (v/α)^β` on `[0, α]` (`α, β > 0`):
`f(v) = (β/α)(v/α)^(β-1)` on `(0, α)` and `0` elsewhere. -/
def powerDensity (α β v : ℝ) : ℝ :=
  if v ∈ Ioo 0 α then β / α * (v / α) ^ (β - 1) else 0

/-- The value family `E` is the power-distribution family of Appendix A.13.1 (p. 40) with
parameters `α θ, β θ > 0`, both increasing in `θ`: `F_θ(v) = (v/α_θ)^{β_θ}` on `[0, α_θ]`. -/
def IsPowerFamily (E : ValueFamily) (α β : ℝ → ℝ) : Prop :=
  (∀ θ ∈ E.Θ, 0 < α θ ∧ 0 < β θ ∧ E.vlo θ = 0 ∧ E.vhi θ = α θ ∧
    ∀ v, E.f θ v = powerDensity (α θ) (β θ) v) ∧
  MonotoneOn α E.Θ ∧ MonotoneOn β E.Θ

end AuctionsExperiments


