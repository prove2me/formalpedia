-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.GU.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:40:29.736538+00:00
-- url     : https://prove2.me/submissions/e94157e7-01a3-4956-b73c-5745e114765f

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_8d.hex_03.Thm_Formalism_ExponentWindows_E_Prim_QQ_mul
import Theorems.hex_c0.hex_63.Thm_Formalism_ExponentWindows_E_Prim_GU_one
import Theorems.hex_e8.hex_b4.Thm_Formalism_ExponentWindows_E_Prim_GU_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O}
namespace Formalism.ExponentWindows.E.Prim
namespace GU
theorem _root_.solution {x : PowerSeries O} (hx : GU B x) (m : ℕ) : GU B (x ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact GU.one
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hx
end GU
end Formalism.ExponentWindows.E.Prim
