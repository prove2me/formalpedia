-- Prove2me | Definitions.hex_25.hex_f2.Def_RobustTechReg_banditPayoff
-- name    : RobustTechReg_banditPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:20.78731+00:00
-- url     : https://prove2.me/theorems/25f2990c-fe2e-5d32-bc29-e682e2bb03b8
-- title:
--   Exponential bandit payoffs (Bandit-1), (Bandit-0)
-- statement:
--   Online Appendix II.1 (p. 8): $u(1,l)=\frac{\lambda u(h)-u(s)}{r}(1-e^{-rl})$ and $u(0,l)=-\frac{u(s)}{r}(1-e^{-rl})$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix II.1, p. 8

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false

namespace RobustTechReg

/-- The **exponential bandit payoffs** of Online Appendix II.1 (p. 8): the agent with flow utility
`u` switches from the risky to the safe arm at level `l`; the risky arm pays `h` at rate `λ` when
it is good, the safe arm pays `s` at rate 1, and payoffs are discounted at rate `r`:
(Bandit-1) `u(1,l) = (λ·u(h) − u(s))/r · (1 − e^{−rl})`,
(Bandit-0) `u(0,l) = −u(s)/r · (1 − e^{−rl})`. -/
noncomputable def banditPayoff (u : ℝ → ℝ) (lam r h s : ℝ) : StatePayoff :=
  ⟨fun l => (lam * u h - u s) / r * (1 - Real.exp (-(r * l))),
    fun l => -(u s / r) * (1 - Real.exp (-(r * l)))⟩

end RobustTechReg


