-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.it_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:38:51.206905+00:00
-- url     : https://prove2.me/submissions/fe383409-37e7-4842-988f-fb27291a0839

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_fd.hex_87.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_it_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (f : PowerSeries O →ₐ[O] PowerSeries O) (k : ℕ) (a b : PowerSeries O) :
    (⇑f)^[k] (a + b) = (⇑f)^[k] a + (⇑f)^[k] b := by
  rw [it_eq, map_add]
end Formalism.ExponentWindows.E.GoodPlacesAlt
