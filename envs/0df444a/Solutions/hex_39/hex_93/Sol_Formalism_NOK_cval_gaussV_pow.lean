-- Prove2me | solution 1 for Formalism.NOK.cval_gaussV_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:27:18.371914+00:00
-- url     : https://prove2.me/submissions/e321c05a-bf12-45e9-8894-b2aad22ad316

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Theorems.hex_98.hex_e4.Thm_Formalism_NOK_cval_gaussV_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.NOK
theorem _root_.solution (hM : GaussMul) (hU : GaussUnit) {x : ℝ} (hx : 0 < x)
    (f : PowerSeries O) (n : ℕ) : gaussV x (f ^ n) = n * gaussV x f := by
  induction n with
  | zero => rw [pow_zero, cval_gaussV_one hU hx.le]; simp
  | succ n ih => rw [pow_succ, hM O x hx, ih]; push_cast; ring
end Formalism.NOK
