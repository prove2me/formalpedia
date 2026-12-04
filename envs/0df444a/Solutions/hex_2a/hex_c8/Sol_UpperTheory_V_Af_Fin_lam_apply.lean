-- Prove2me | solution 1 for UpperTheory.V.Af.Fin.lam_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:47.487485+00:00
-- url     : https://prove2.me/submissions/66e82c98-fee2-4570-b202-2e33c79ef611

import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
namespace UpperTheory.V.Af.Fin
theorem _root_.solution (X : Matrix (Fin n) (Fin n) (mixedSpace K)) :
    lam K n X = uAction (UniversalEnvelopingAlgebra.ι ℝ (toLie K n X)) := rfl
end UpperTheory.V.Af.Fin
