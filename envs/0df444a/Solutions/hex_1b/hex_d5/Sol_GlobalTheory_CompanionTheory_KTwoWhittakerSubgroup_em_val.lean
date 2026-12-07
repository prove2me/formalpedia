-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.em_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:59:02.60157+00:00
-- url     : https://prove2.me/submissions/c29356db-0957-4725-bb39-12fba8ca5ecc

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Theorems.hex_8b.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_det_three_points_eq_expansion
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_det_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
theorem _root_.solution (h : GL (Fin 2) F) : (Ad3.K.GL2LocalData.em h).val =
    !![h.val 0 0, h.val 0 1, 0; h.val 1 0, h.val 1 1, 0; 0, 0, 1] := by
  have hd : (!![h.val 0 0, h.val 0 1, 0; h.val 1 0, h.val 1 1, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) F).det ≠ 0 := by
    rw [det_three_points_eq_expansion]
    exact det_ne h
  unfold Ad3.K.GL2LocalData.em
  rw [dif_pos hd]
  rfl
end GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
