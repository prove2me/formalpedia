-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.normal_form_x0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:25:46.402464+00:00
-- url     : https://prove2.me/submissions/02e9b384-8182-44e3-a016-cd20d1875957

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_7f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLNf
import Theorems.hex_c7.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_zb
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_6c.hex_28.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_lower_minor_of_level_point
import Theorems.hex_3b.hex_f2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_upper_minor_of_level_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution : NormalFormsAtBasePoint := by
  intro k r j hj Z τ γ hZ hτ hγ
  refine ⟨fun a p ha => ?_, fun a p ha => ?_⟩
  · rw [upper_minor_of_level_point hj Z τ γ a p ha]
    by_cases hp : p.val < j + 1
    · rw [dif_pos hp, if_pos hp]
      exact zfull_zb Z τ _ _
    · rw [dif_neg hp, if_neg hp]
  · rw [lower_minor_of_level_point hj hZ hτ hγ a p ha]
    by_cases hp : r + k < p.val ∧ 2 * r + k - p.val < j + 1
    · rw [dif_pos hp, if_pos hp]
      exact congrArg star (zfull_zb Z τ _ _)
    · rw [dif_neg hp, if_neg hp]
end Formalism.FourierDecayAlt.P.CutHL
