-- Prove2me | Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
-- name    : AnonPricingLarge_earStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:50.522343+00:00
-- url     : https://prove2.me/theorems/4efbd148-a65a-5caf-9c17-0fc8d17c54ce
-- title:
--   Ex ante relaxation of the worst case $\mathrm{EAR}^*_k=R^*_k(\alpha_k)$
-- statement:
--   For triangular instances $\mathrm{EAR}(F)=R(Q^{-1}(k))$ (Section 3.3), and for the worst case $\mathrm{EAR}(F^*)=R(\alpha)$ (equation (11)). Here $\mathrm{EAR}^*_k=R^*_k(\alpha_k)$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.3, p. 15 and equation (11), p. 16

import Mathlib
import Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
import Definitions.hex_f9.hex_76.Def_AnonPricingLarge_alphaStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Ex ante relaxation `EAR(F*)` of the worst case.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.3, p. 15: "In the `k`-unit
setting, when focusing on instances with triangular distributions, the ex ante relaxation takes a particularly
simple form. Specifically, `EAR(F) := R(Q^{−1}(k))`", and (11), p. 16: "`EAR(F*) = R(α)`".

`earStar k = R*_k(α_k)`. -/
noncomputable def earStar (k : ℕ) : ℝ := RStar k (alphaStar k)

end AnonPricingLarge


