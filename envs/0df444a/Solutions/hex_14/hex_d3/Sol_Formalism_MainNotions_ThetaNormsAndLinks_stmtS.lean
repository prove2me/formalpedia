-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmtS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:52.265226+00:00
-- url     : https://prove2.me/submissions/38790c10-b6b8-4deb-ba8d-be7783e6f83a

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_64.hex_e0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_integral_all_places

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
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : ScaledGeneratorsIntegral D X := by
  intro h j h1 h2
  have H := fun la => integral_all_places D X h j h1 h2 la
  refine ⟨fun F hF => ?_, fun F hF => ?_, fun F hF => ?_, fun F hF => ?_⟩
  · exact ((X.W j h1 h2).Mlat_eq _ F).2 fun la y => (H la).1 F hF y
  · exact ((X.W j h1 h2).Mlat_eq _ F).2 fun la y => (H la).2.1 F hF y
  · exact ((X.W j h1 h2).Mlat_eq _ F).2 fun la y => (H la).2.2.1 F hF y
  · exact ((X.W j h1 h2).Mlat_eq _ F).2 fun la y => (H la).2.2.2 F hF y
end Formalism.MainNotions.ThetaNormsAndLinks
