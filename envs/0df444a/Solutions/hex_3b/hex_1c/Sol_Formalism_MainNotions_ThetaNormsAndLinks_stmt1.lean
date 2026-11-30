-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmt1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:21.700074+00:00
-- url     : https://prove2.me/submissions/41d5e7b0-3c90-479d-a18f-1bd1f70c4844

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_8e.hex_9e.Thm_Formalism_MainNotions_ThetaNormsAndLinks_MetX_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) : IntegralityFromMetric D X Z :=
  fun h => ⟨fun d i => (Z.mg d i).int (h.1 d i), fun N i => (Z.mc N i).int (h.2 N i)⟩
end Formalism.MainNotions.ThetaNormsAndLinks
