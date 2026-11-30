-- Prove2me | solution 1 for O3.ogmg_velocity_p_relation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:27.609326+00:00
-- url     : https://prove2.me/submissions/61a55dfa-6860-4c8f-8de9-00ece25dd68c

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_76.hex_80.Thm_O3_ogmgV_eq
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_e1.hex_dc.Thm_O3_ogmgState_succ_current
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_e8.hex_01.Thm_O3_stage9P_gradient_eq
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero


attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgState_succ_previousV

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution (cfg : OGMGExecutionConfig d)
    (hM : cfg.M ≠ 0)
    (hθ : ∀ i, cfg.theta i ≠ 0)
    (hden : ∀ i, 2 * cfg.theta i - 1 ≠ 0) :
    ∀ i,
      cfg.M • (ogmgV cfg i - (ogmgState cfg i).previousV) =
        (-cfg.theta i) •
          (stage9P cfg.theta (ogmgGradient cfg) i +
            stage9P cfg.theta (ogmgGradient cfg) (i + 1)) := by
  intro i
  induction i with
  | zero =>
      funext j
      simp only [ogmgV, ogmgState, ogmgGradient, ogmgObservation,
        PairOracle.observe, stage9P, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add]
      field_simp [hM, hθ 0]
      ring
  | succ i ih =>
      have hgi := stage9P_gradient_eq
        (theta := cfg.theta) (g := ogmgGradient cfg) (hθ i)
      have hgis := stage9P_gradient_eq
        (theta := cfg.theta) (g := ogmgGradient cfg) (hθ (i + 1))
      rw [ogmgState_succ_previousV, ogmgV_eq, ogmgState_succ_current]
      funext j
      have ihj := congrFun ih j
      have hgij := congrFun hgi j
      have hgisj := congrFun hgis j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ihj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgij
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgisj
      have hvuj :
          cfg.M * (ogmgV cfg i j - (ogmgState cfg i).current j) =
            -ogmgGradient cfg i j := by
        rw [ogmgV_eq]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hM]
        ring
      have ihdiv :
          ogmgV cfg i j - (ogmgState cfg i).previousV j =
            (-(cfg.theta i *
              (stage9P cfg.theta (ogmgGradient cfg) i j +
                stage9P cfg.theta (ogmgGradient cfg) (i + 1) j))) / cfg.M := by
        apply (eq_div_iff hM).2
        calc
          (ogmgV cfg i j - (ogmgState cfg i).previousV j) * cfg.M =
              cfg.M * (ogmgV cfg i j - (ogmgState cfg i).previousV j) := by ring
          _ = _ := by rw [ihj]; ring
      have hvudiv :
          ogmgV cfg i j - (ogmgState cfg i).current j =
            (-ogmgGradient cfg i j) / cfg.M := by
        apply (eq_div_iff hM).2
        calc
          (ogmgV cfg i j - (ogmgState cfg i).current j) * cfg.M =
              cfg.M * (ogmgV cfg i j - (ogmgState cfg i).current j) := by ring
          _ = _ := hvuj
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ihdiv, hvudiv, hgij, hgisj]
      have hden' : cfg.theta i * 2 - 1 ≠ 0 := by
        intro h
        apply hden i
        linarith
      field_simp [hM, hθ i, hθ (i + 1), hden i, hden']
      ring
end O3
