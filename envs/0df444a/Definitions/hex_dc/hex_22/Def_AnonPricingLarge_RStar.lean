-- Prove2me | Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
-- name    : AnonPricingLarge_RStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:03.325567+00:00
-- url     : https://prove2.me/theorems/dc22fa1a-f700-500e-93d6-1276b3369193
-- title:
--   Cumulative monopoly revenue $R^*_k(x)=x\cdot(-\ln D^*_k(x))$
-- statement:
--   Equation (1): in the large market limit $R(x)=x\cdot(-\ln D_1(x))$. Here $R^*_k(x)=x\,\lambda^*_k(x)$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Section 3.2, equation (1), p. 11

import Mathlib
import Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **Cumulative monopoly revenue `R(x)` of the worst case.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.2, equation (1),
p. 11: "in the large market limit where `ε → 0`, we have `R(x) = x · (−ln D_1(x))`."

`RStar k x = x · λ*_k(x)` (`= x · (−ln D*_k(x))`). -/
noncomputable def RStar (k : ℕ) (x : ℝ) : ℝ := x * lamStar k x

end AnonPricingLarge


