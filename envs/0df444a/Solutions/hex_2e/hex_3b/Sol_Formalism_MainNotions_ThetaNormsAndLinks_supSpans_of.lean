-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.supSpans_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:47:08.948437+00:00
-- url     : https://prove2.me/submissions/42a4757d-2947-4fe2-bc32-2405553f2fde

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
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (E : IntegralHeckeForms.XD D) (h : IntegralHeckeForms.adm3 D E) (hO : SupSpansOffPairs D) : SupSpansPsiPart D := fun i j hj b => by
  by_cases hi : D.ntw.NonzeroIndexPlace i
  · exact (h i hi j hj b).2.2.1
  · exact hO i hi j hj b
end Formalism.MainNotions.ThetaNormsAndLinks
