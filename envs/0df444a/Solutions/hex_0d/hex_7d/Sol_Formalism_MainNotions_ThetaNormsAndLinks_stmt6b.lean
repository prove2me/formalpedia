-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmt6b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:35.617864+00:00
-- url     : https://prove2.me/submissions/4bc36690-60d3-4c7c-8ed4-a64960dd9ad6

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_5d.hex_4a.Thm_Formalism_MainNotions_ThetaNormsAndLinks_span_Mj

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
theorem _root_.solution (D : D7) (C : NChoice D) : ShareRankFromInputs D C := by
  rintro ⟨hS, hT⟩ w j hj b
  refine ⟨?_, ?_⟩
  · unfold LiftErrorLocal.rkK LiftErrorLocal.spK
    rw [hS _ j hj b]
  · unfold LiftErrorLocal.rkK
    rw [span_Mj D _ j b (hS _ j hj b)]
    exact hT w j hj b
end Formalism.MainNotions.ThetaNormsAndLinks
