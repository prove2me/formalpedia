-- Prove2me | Definitions.hex_e1.hex_d8.Def_AutobidSPPE_eps
-- name    : AutobidSPPE_eps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-11-08T18:03:02.728062+00:00
-- url     : https://prove2.me/theorems/e1d8e250-ebc5-4dac-9931-7cab5bd53330
-- title:
--   $\varepsilon=\min\{1/2,a/(4L_p(b_0+D_{\mathrm{tri}}))\}$
-- statement:
--   The auxiliary damping ratio
--   $$
--   \varepsilon=\min\Big\{\frac12,\ \frac{a}{4L_p(b_0+D_{\mathrm{tri}})}\Big\},\qquad a=\underline\gamma .
--   $$
-- source:
--   Chen–Morgenstern–Yang, Convergent Dynamics in Second Price Autobidding Games, STOC 2027 submission (manuscript sha256 185cb93f…77659a6), (12), p.11

import Mathlib
import Definitions.hex_c9.hex_5d.Def_AutobidSPPE_gammaLow
import Definitions.hex_40.hex_b7.Def_AutobidSPPE_Lp
import Definitions.hex_c8.hex_55.Def_AutobidSPPE_b0
import Definitions.hex_e6.hex_bd.Def_AutobidSPPE_Dtri

namespace AutobidSPPE

/-- `ε = min{1/2, a/(4L_p(b₀ + D_tri))}`, `a = γ̲` (Chen–Morgenstern–Yang, *Convergent Dynamics in Second Price Autobidding Games*, STOC 2027 submission manuscript (sha256 185cb93f…77659a6), (12), p.11). -/
noncomputable def eps {n : ℕ} (vhat ρ : Fin n → ℝ) : ℝ :=
  min (1 / 2) (gammaLow vhat ρ / (4 * Lp vhat ρ * (b0 vhat ρ + Dtri vhat ρ)))

end AutobidSPPE


