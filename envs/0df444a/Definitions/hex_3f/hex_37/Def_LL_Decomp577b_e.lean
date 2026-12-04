-- Prove2me | Definitions.hex_3f.hex_37.Def_LL_Decomp577b_e
-- name    : LL_Decomp577b_e
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:36:08.4102+00:00
-- url     : https://prove2.me/theorems/3f37e0f4-1730-5148-b19a-dbb19573f484
-- title:
--   The additive character $e(t)=e^{2\pi it}$
-- statement:
--   For real $t$, the complex number $e(t)=\exp(2\pi i t)$.

import Mathlib

namespace LL_Decomp577b

noncomputable section

open Finset Real

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

end

end LL_Decomp577b


