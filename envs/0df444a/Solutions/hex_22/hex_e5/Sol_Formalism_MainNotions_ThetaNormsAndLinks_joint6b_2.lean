-- Prove2me | solution 2 for Formalism.MainNotions.ThetaNormsAndLinks.joint6b
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:53.598488+00:00
-- url     : https://prove2.me/submissions/d042af53-12f0-4e3f-9440-5410445222a6

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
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
variable (D : D7) (L : SizeData₂ D) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
theorem solution : ShareLatticeRanks D nch = LiftErrorLocal.TorsionSectionsReflex D nch := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
