-- Prove2me | solution 1 for Formalism.ExponentWindows.E.partner_lattice_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:41:00.546152+00:00
-- url     : https://prove2.me/submissions/3d0fadd4-c61c-410a-85ba-14f773bf12bc

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_3e.hex_14.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_bij_Lam
import Theorems.hex_01.hex_86.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_partner_gen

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
theorem _root_.solution : PartnerOf := by
  intro O _ B n _ V _ _ L c ell H r S j M g sig e hj hG hT he h9 hH hI hP hA hF hS
  exact partner_gen S hj hG hT he h9 hH hI (bij_Lam L H ell hP) hA hF hS
end Formalism.ExponentWindows.E
