-- Prove2me | solution 1 for O3.euclideanEstimateFunction_eq_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:28.551908+00:00
-- url     : https://prove2.me/submissions/f6666b3f-75bc-4186-9465-fb642076c0dc

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_69.hex_2b.Thm_O3_euclideanEstimateState_succ_cumulative
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_3d.hex_33.Thm_O3_Stage8EuclideanMinimizer_euclideanPsi_add_linearization
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


attribute [local simp] O3.euclideanEstimateState_zero

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) : ∀ k x,
    euclideanEstimateFunction P M k x =
      Stage8EuclideanMinimizer.euclideanPsi M P.x0
        (euclideanEstimateState P M k).cumulativeGradient
        (euclideanEstimateConstant P M k) x := by
  intro k
  induction k with
  | zero =>
      intro x
      simp [euclideanEstimateFunction, euclideanEstimateConstant,
        Stage8EuclideanMinimizer.euclideanPsi, pairing]
  | succ k ih =>
      intro x
      simp only [euclideanEstimateFunction]
      rw [ih x]
      rw [Stage8EuclideanMinimizer.euclideanPsi_add_linearization]
      simp only [euclideanEstimateConstant,
        euclideanEstimateState_succ_cumulative]
end O3
