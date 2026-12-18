-- Prove2me | Definitions.hex_ea.hex_23.Def_RobustTechReg_crraPayoff
-- name    : RobustTechReg_crraPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:17.224639+00:00
-- url     : https://prove2.me/theorems/ea23e257-eec7-52a1-adb1-d5892079f266
-- title:
--   CRRA payoffs over consumption and linear Pigouvian taxes
-- statement:
--   CRRA utility with risk aversion $\gamma$, normalized at $c=1$: $(c^{1-\gamma}-1)/(1-\gamma)$ ($\log c$ for $\gamma=1$). The CRRA payoff over technology uses consumption $c(1,l)=e^{al}$, $c(0,l)=e^{-bl}$ (Example 1, p. 36; footnote 5 of Online Appendix III). The linear Pigouvian tax is $\varphi_l=\alpha l$ (§4, p. 34).
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Example 1, p. 36; Online Appendix III, pp. 10–11

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

namespace RobustTechReg

/-- CRRA utility of consumption with risk aversion `γ`, normalized so that `c = 1` (zero
technology) gives utility `0`: `(c^{1−γ} − 1)/(1 − γ)` for `γ ≠ 1` and `log c` for `γ = 1`
(Example 1, p. 36; Online Appendix III, footnote 5). -/
noncomputable def crra (γ c : ℝ) : ℝ :=
  if γ = 1 then Real.log c else (c ^ (1 - γ) - 1) / (1 - γ)

/-- The CRRA payoff over technology of Example 1 (p. 36): consumption `c(1,l) = exp(a·l)` if the
technology is beneficial and `c(0,l) = exp(−b·l)` if it is harmful, valued by `crra γ`. -/
noncomputable def crraPayoff (γ a b : ℝ) : StatePayoff :=
  ⟨fun l => crra γ (Real.exp (a * l)), fun l => crra γ (Real.exp (-(b * l)))⟩

/-- The linear Pigouvian tax `φ_l = α·l` (§4, p. 34), as a deterministic mechanism. -/
noncomputable def linearTax {Ω : Type*} (L : TechSpace) (α : ℝ) : L.Lvl → Ω → EReal :=
  fun l _ => ((α * (l : ℝ) : ℝ) : EReal)

end RobustTechReg


