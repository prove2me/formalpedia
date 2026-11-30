-- Prove2me | solution 1 for O3.euclideanEstimateFunction_le_model
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:01.583068+00:00
-- url     : https://prove2.me/submissions/1b260e30-3a7e-420d-8eaa-a65f61491265

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_34.hex_db.Thm_O3_euclideanA_increment_pos
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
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
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (_hM : 0 < M) : ∀ k x,
    euclideanEstimateFunction P M k x ≤
      M / 2 * (lpNorm 2 (x - P.x0)) ^ (2 : ℕ) + euclideanA k * P.f x := by
  intro k
  induction k with
  | zero =>
      intro x
      simp [euclideanEstimateFunction]
  | succ k ih =>
      intro x
      let a := euclideanWeight (euclideanA k)
      let observation := euclideanEstimateObservation P M k
      have hfirst := Stage3Anchor.firstOrderConvex_of_coordinateGradient
        P.convex P.gradient_spec observation.point x
      have hlinear : observation.value +
          pairing observation.gradient (x - observation.point) ≤ P.f x := by
        simpa only [observation, euclideanEstimateObservation,
          PairOracle.observe, AdmissibleInstance.oracle] using hfirst
      have ha : 0 ≤ a := (euclideanA_increment_pos k).le
      have hprev := ih x
      rw [euclideanA_succ]
      change euclideanEstimateFunction P M k x + a *
          (observation.value + pairing observation.gradient
            (x - observation.point)) ≤
        M / 2 * lpNorm 2 (x - P.x0) ^ (2 : ℕ) +
          (euclideanA k + a) * P.f x
      nlinarith
end O3
