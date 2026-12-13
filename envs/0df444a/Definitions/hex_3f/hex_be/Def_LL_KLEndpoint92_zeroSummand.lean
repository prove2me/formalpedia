-- Prove2me | Definitions.hex_3f.hex_be.Def_LL_KLEndpoint92_zeroSummand
-- name    : LL_KLEndpoint92_zeroSummand
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T19:38:45.039361+00:00
-- url     : https://prove2.me/theorems/3fbea982-c0f1-5f6a-99c7-65b4eed6e58a
-- title:
--   Zero summand
-- statement:
--   For a zero $\rho$ of $\zeta$ with $0<\operatorname{Re}\rho<1$, the order of vanishing of $\zeta$ at $\rho$ times $|G(\rho)|$ times $X^{\operatorname{Re}\rho-1}$.

import Mathlib
import Definitions.hex_ad.hex_d8.Def_LL_KLEndpoint92_smoothingG

namespace LL_KLEndpoint92

noncomputable section

open Real Set MeasureTheory

noncomputable def zeroSummand (m : ℕ) (δ u X : ℝ)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
  (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u ρ‖ *
    X ^ ((ρ : ℂ).re - 1)

end

end LL_KLEndpoint92


