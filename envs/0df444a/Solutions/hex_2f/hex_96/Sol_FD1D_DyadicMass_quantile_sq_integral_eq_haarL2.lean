-- Prove2me | solution 1 for FD1D.DyadicMass.quantile_sq_integral_eq_haarL2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:26:02.829988+00:00
-- url     : https://prove2.me/submissions/42d40671-43dd-4629-9cdf-6263bfa47e1d

import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_96.hex_54.Thm_FD1D_DyadicMass_cdf_sub_linear_eq_haarCombination
import Theorems.hex_45.hex_d9.Thm_FD1D_DyadicMass_haarCombination_eq_zero_of_outside
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_37.hex_2c.Thm_FD1D_FiniteLaw_timeAverage_mass
import Theorems.hex_d9.hex_f4.Thm_FD1D_FiniteLaw_timeLiftPerm_apply
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
import Theorems.hex_13.hex_94.Thm_FD1D_TreeSymmetry_permuteLaw_mass
import Theorems.hex_16.hex_68.Thm_FD1D_TreeSymmetry_stateAggregate_eq_aggregatedInventory
import Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
import Theorems.hex_ba.hex_cb.Thm_FD1D_V5_Dynamics_kernel_apply
import Theorems.hex_53.hex_25.Thm_FD1D_V5_Transport_stateDyadicMassAt_leaf_probability
import Theorems.hex_82.hex_59.Thm_FD1D_V5_TreePolicy_intervalMass_leftChild
import Theorems.hex_4f.hex_27.Thm_FD1D_V5_TreePolicy_intervalMass_rightChild
import Theorems.hex_7e.hex_84.Thm_FD1D_V5_TreePolicy_intervalMass_root
import Theorems.hex_02.hex_30.Thm_FD1D_V5_TreePolicy_rate_leftChild
import Theorems.hex_d7.hex_d3.Thm_FD1D_V5_TreePolicy_rate_rightChild
import Theorems.hex_94.hex_10.Thm_FD1D_V5_TreePolicy_rate_root
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.FiniteLaw.timeAverage_mass
attribute [local simp] FD1D.FiniteLaw.timeLiftPerm_apply
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.TreeSymmetry.inventoryPerm_singleton
attribute [local simp] FD1D.TreeSymmetry.permuteLaw_mass
attribute [local simp] FD1D.TreeSymmetry.stateAggregate_eq_aggregatedInventory
attribute [local simp] FD1D.V5.Dynamics.deletionRule_prob
attribute [local simp] FD1D.V5.Dynamics.kernel_apply
attribute [local simp] FD1D.V5.Transport.stateDyadicMassAt_leaf_probability
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_leftChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_rightChild
attribute [local simp] FD1D.V5.TreePolicy.intervalMass_root
attribute [local simp] FD1D.V5.TreePolicy.rate_leftChild
attribute [local simp] FD1D.V5.TreePolicy.rate_rightChild
attribute [local simp] FD1D.V5.TreePolicy.rate_root
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.weightedLevel_zero


section
namespace FD1D
noncomputable section
open Set MeasureTheory intervalIntegral
namespace DyadicMass
private theorem integral_sq_affine
    (alpha beta a b : ℝ) :
    (∫ x in a..b, (alpha * x + beta) ^ 2) =
      alpha ^ 2 * (b ^ 3 - a ^ 3) / 3 +
        alpha * beta * (b ^ 2 - a ^ 2) +
        beta ^ 2 * (b - a) := by
  have hpow :
      IntervalIntegrable (fun x : ℝ => x ^ 2) volume a b :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hid :
      IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable _ _
  have hconst :
      IntervalIntegrable (fun _ : ℝ => beta ^ 2) volume a b :=
    continuous_const.intervalIntegrable _ _
  rw [show (fun x : ℝ => (alpha * x + beta) ^ 2) =
      fun x => alpha ^ 2 * x ^ 2 +
        (2 * alpha * beta) * x + beta ^ 2 by
    funext x
    ring]
  rw [intervalIntegral.integral_add
    ((hpow.const_mul _).add (hid.const_mul _)) hconst]
  rw [intervalIntegral.integral_add
    (hpow.const_mul _) (hid.const_mul _)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_pow,
    integral_id,
    intervalIntegral.integral_const]
  ring
private theorem quantileIntegrand_intervalIntegrable
    {L : ℕ} (q : DyadicMass L) (hq : q.allNonneg)
    (A P C : ℝ) :
    IntervalIntegrable
      (fun u => (A + P * q.quantile (u - C) - u) ^ 2)
      volume C (C + q.total) := by
  have htotal : 0 ≤ q.total := q.total_nonneg hq
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  apply Measure.integrableOn_of_bounded
    (by simp [Real.volume_Icc])
    (((measurable_const.add
      (measurable_const.mul
        (q.quantile_measurable.comp
          (measurable_id.sub measurable_const)))).sub
      measurable_id).pow_const 2).aestronglyMeasurable
    (M := (|A| + |P| + |C| + q.total) ^ 2)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro u hu
  have huLocal0 : 0 ≤ u - C := by linarith [hu.1]
  have huLocal1 : u - C ≤ q.total := by linarith [hu.2]
  have hquant := q.quantile_mem_unit hq huLocal0 huLocal1
  have hquantAbs : |q.quantile (u - C)| ≤ 1 := by
    rw [abs_of_nonneg hquant.1]
    exact hquant.2
  have huAbs : |u| ≤ |C| + q.total := by
    calc
      |u| = |C + (u - C)| := by ring_nf
      _ ≤ |C| + |u - C| := abs_add_le _ _
      _ = |C| + (u - C) := by rw [abs_of_nonneg huLocal0]
      _ ≤ |C| + q.total := by linarith
  have hPquant : |P * q.quantile (u - C)| ≤ |P| := by
    rw [abs_mul]
    nlinarith [abs_nonneg P]
  have hinner :
      |A + P * q.quantile (u - C) - u| ≤
        |A| + |P| + |C| + q.total := by
    calc
      |A + P * q.quantile (u - C) - u| ≤
          |A + P * q.quantile (u - C)| + |u| :=
        abs_sub _ _
      _ ≤ |A| + |P * q.quantile (u - C)| + |u| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ |A| + |P| + (|C| + q.total) := by
        gcongr
      _ = _ := by ring
  change ‖(A + P * q.quantile (u - C) - u) ^ 2‖ ≤
    (|A| + |P| + |C| + q.total) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hB : 0 ≤ |A| + |P| + |C| + q.total := by positivity
  rw [sq_le_sq, abs_of_nonneg hB]
  exact hinner
private theorem cdfIntegrand_intervalIntegrable
    {L : ℕ} (q : DyadicMass L) (hq : q.allNonneg)
    (A P C : ℝ) (hP : 0 < P) :
    IntervalIntegrable
      (fun z =>
        (C + q.piecewiseCDF ((z - A) / P) - z) ^ 2)
      volume A (A + P) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  apply Measure.integrableOn_of_bounded
    (by simp [Real.volume_Icc])
    (((measurable_const.add
      (q.piecewiseCDF_measurable.comp
        ((measurable_id.sub measurable_const).div_const P))).sub
      measurable_id).pow_const 2).aestronglyMeasurable
    (M := (|C| + |q.total| + |A| + |P|) ^ 2)
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro z hz
  have hlocal0 : 0 ≤ (z - A) / P :=
    div_nonneg (by linarith [hz.1]) hP.le
  have hlocal1 : (z - A) / P ≤ 1 := by
    apply (div_le_one hP).2
    linarith [hz.2]
  have hF0 := q.piecewiseCDF_nonneg hq hlocal0 hlocal1
  have hF1 := q.piecewiseCDF_le_total hq hlocal0 hlocal1
  have htotal : 0 ≤ q.total := q.total_nonneg hq
  have hzAbs : |z| ≤ |A| + |P| := by
    have ht : 0 ≤ z - A := by linarith [hz.1]
    have htP : z - A ≤ P := by linarith [hz.2]
    calc
      |z| = |A + (z - A)| := by ring_nf
      _ ≤ |A| + |z - A| := abs_add_le _ _
      _ = |A| + (z - A) := by rw [abs_of_nonneg ht]
      _ ≤ |A| + |P| := by
        rw [abs_of_pos hP]
        linarith
  have hFAbs :
      |q.piecewiseCDF ((z - A) / P)| ≤ |q.total| := by
    rw [abs_of_nonneg hF0, abs_of_nonneg htotal]
    exact hF1
  have hinner :
      |C + q.piecewiseCDF ((z - A) / P) - z| ≤
        |C| + |q.total| + |A| + |P| := by
    calc
      |C + q.piecewiseCDF ((z - A) / P) - z| ≤
          |C + q.piecewiseCDF ((z - A) / P)| + |z| :=
        abs_sub _ _
      _ ≤ |C| + |q.piecewiseCDF ((z - A) / P)| + |z| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ |C| + |q.total| + (|A| + |P|) := by
        gcongr
      _ = _ := by ring
  change ‖(C + q.piecewiseCDF ((z - A) / P) - z) ^ 2‖ ≤
    (|C| + |q.total| + |A| + |P|) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hB : 0 ≤ |C| + |q.total| + |A| + |P| := by positivity
  rw [sq_le_sq, abs_of_nonneg hB]
  exact hinner
private theorem quantileEnergyAt_eq
    {L : ℕ} (q : DyadicMass L) (hq : q.allNonneg)
    (A P C : ℝ) (hP : 0 < P) :
    quantileEnergyAt A P C q =
      spatialEnergyAt A P C q +
        ((C + q.total - (A + P)) ^ 3 - (C - A) ^ 3) / 3 := by
  induction q generalizing A P C with
  | leaf s =>
      simp only [quantileEnergyAt, spatialEnergyAt, quantile, total]
      by_cases hs : s = 0
      · subst s
        rw [add_zero, intervalIntegral.integral_same]
        rw [show (fun z : ℝ =>
            (C + 0 * ((z - A) / P) - z) ^ 2) =
              fun z => ((-1) * z + C) ^ 2 by
          funext z
          ring]
        rw [integral_sq_affine]
        ring
      · have hspos : 0 < s := lt_of_le_of_ne hq (Ne.symm hs)
        rw [show (fun u : ℝ =>
            (A + P * ((u - C) / s) - u) ^ 2) =
              fun u => ((P / s - 1) * u +
                (A - P * C / s)) ^ 2 by
          funext u
          field_simp [hs]
          ring]
        rw [show (fun z : ℝ =>
            (C + s * ((z - A) / P) - z) ^ 2) =
              fun z => ((s / P - 1) * z +
                (C - s * A / P)) ^ 2 by
          funext z
          field_simp [hP.ne']
          ring]
        rw [integral_sq_affine, integral_sq_affine]
        field_simp [hs, hP.ne']
        ring
  | @branch L l r ihl ihr =>
      have hl0 : 0 ≤ l.total := l.total_nonneg hq.1
      have hr0 : 0 ≤ r.total := r.total_nonneg hq.2
      let f : ℝ → ℝ := fun u =>
        (A + P * (branch l r).quantile (u - C) - u) ^ 2
      have hfLeft :
          IntervalIntegrable f volume C (C + l.total) := by
        apply (quantileIntegrand_intervalIntegrable
          (branch l r) hq A P C).mono_set
        rw [uIcc_of_le (by linarith),
          uIcc_of_le (by simp only [total]; linarith)]
        exact Icc_subset_Icc (le_refl _) (by
          simp only [total]
          linarith)
      have hfRight :
          IntervalIntegrable f volume (C + l.total)
            (C + (branch l r).total) := by
        apply (quantileIntegrand_intervalIntegrable
          (branch l r) hq A P C).mono_set
        rw [uIcc_of_le (by simp only [total]; linarith),
          uIcc_of_le (by simp only [total]; linarith)]
        exact Icc_subset_Icc (by linarith) (le_refl _)
      have hsplit :
          (∫ u in C..C + (branch l r).total, f u) =
            (∫ u in C..C + l.total, f u) +
              ∫ u in C + l.total..C + (branch l r).total, f u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          hfLeft hfRight]
      have hleft :
          (∫ u in C..C + l.total, f u) =
            quantileEnergyAt A (P / 2) C l := by
        unfold quantileEnergyAt
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp [f]
        simp only [DyadicMass.quantile]
        rw [if_pos (by
          rw [uIcc_of_le (by linarith)] at hu
          linarith [hu.2])]
        ring_nf
      have hright :
          (∫ u in C + l.total..C + (branch l r).total, f u) =
            quantileEnergyAt (A + P / 2) (P / 2)
              (C + l.total) r := by
        unfold quantileEnergyAt
        simp only [DyadicMass.total]
        rw [show C + (l.total + r.total) =
            C + l.total + r.total by ring]
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro u hu
        dsimp [f]
        simp only [DyadicMass.quantile]
        rw [if_neg (by linarith [hu.1])]
        ring_nf
      rw [quantileEnergyAt]
      change (∫ u in C..C + (l.total + r.total), f u) = _
      rw [show (∫ u in C..C + (l.total + r.total), f u) =
          (∫ u in C..C + (branch l r).total, f u) by rfl,
        hsplit, hleft, hright,
        ihl hq.1 A (P / 2) C (by positivity),
        ihr hq.2 (A + P / 2) (P / 2) (C + l.total)
          (by positivity)]
      simp only [spatialEnergyAt, total]
      ring
private theorem spatialEnergyAt_eq_cdfIntegral
    {L : ℕ} (q : DyadicMass L) (hq : q.allNonneg)
    (A P C : ℝ) (hP : 0 < P) :
    spatialEnergyAt A P C q =
      ∫ z in A..A + P,
        (C + q.piecewiseCDF ((z - A) / P) - z) ^ 2 := by
  induction q generalizing A P C with
  | leaf s => rfl
  | @branch L l r ihl ihr =>
      let f : ℝ → ℝ := fun z =>
        (C + (branch l r).piecewiseCDF ((z - A) / P) - z) ^ 2
      have hfLeft :
          IntervalIntegrable f volume A (A + P / 2) := by
        apply (cdfIntegrand_intervalIntegrable
          (branch l r) hq A P C hP).mono_set
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (le_refl _) (by linarith)
      have hfRight :
          IntervalIntegrable f volume (A + P / 2) (A + P) := by
        apply (cdfIntegrand_intervalIntegrable
          (branch l r) hq A P C hP).mono_set
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith) (le_refl _)
      have hsplit :
          (∫ z in A..A + P, f z) =
            (∫ z in A..A + P / 2, f z) +
              ∫ z in A + P / 2..A + P, f z := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          hfLeft hfRight]
      have hleft :
          (∫ z in A..A + P / 2, f z) =
            ∫ z in A..A + P / 2,
              (C + l.piecewiseCDF ((z - A) / (P / 2)) - z) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro z hz
        dsimp [f]
        simp only [DyadicMass.piecewiseCDF]
        rw [
          if_pos (by
            rw [uIcc_of_le (by linarith)] at hz
            apply (div_le_iff₀ hP).2
            linarith [hz.2])]
        congr 3
        field_simp [hP.ne']
      have hright :
          (∫ z in A + P / 2..A + P, f z) =
            ∫ z in A + P / 2..A + P,
              (C + l.total +
                r.piecewiseCDF
                  ((z - (A + P / 2)) / (P / 2)) - z) ^ 2 := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
        intro z hz
        dsimp [f]
        simp only [DyadicMass.piecewiseCDF]
        rw [
          if_neg (by
            intro h
            have := (div_le_iff₀ hP).1 h
            linarith [hz.1])]
        have harg :
            2 * ((z - A) / P) - 1 =
              (z - (A + P / 2)) / (P / 2) := by
          field_simp [hP.ne']
          ring
        rw [harg]
        ring
      rw [spatialEnergyAt, ihl hq.1 A (P / 2) C (by positivity),
        ihr hq.2 (A + P / 2) (P / 2) (C + l.total)
          (by positivity)]
      rw [show A + P / 2 + P / 2 = A + P by ring,
        hsplit, hleft, hright]
private theorem haarCombination_sq_support
    {L : ℕ} (b : CompleteHaarNode L → ℝ) :
    Function.support
        (fun z =>
          haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L)) b z ^ 2) ⊆
      Ioc (0 : ℝ) 1 := by
  intro z hz
  by_contra hmem
  have hout : z ≤ 0 ∨ 1 ≤ z := by
    by_cases hz0 : z ≤ 0
    · exact Or.inl hz0
    · exact Or.inr (le_of_not_gt fun hz1 =>
        hmem ⟨lt_of_not_ge hz0, hz1.le⟩)
  apply hz
  change haarCombination (haarNodeLeft (L := L))
      (haarNodeWidth (L := L)) b z ^ 2 = 0
  rw [haarCombination_eq_zero_of_outside b hout]
  norm_num
end DyadicMass
end
end FD1D
end

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory intervalIntegral
open FD1D.DyadicMass
namespace FD1D.DyadicMass
theorem _root_.solution
    {L : ℕ} (q : DyadicMass L) (hq : q.IsProbability) :
    (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2) =
      haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        q.nodeCoefficient := by
  have hquantile :=
    quantileEnergyAt_eq q hq.nonneg 0 1 0 (by norm_num)
  have hspatial :=
    spatialEnergyAt_eq_cdfIntegral q hq.nonneg 0 1 0 (by norm_num)
  simp only [quantileEnergyAt, hq.total_eq_one, zero_add, one_mul,
    zero_sub, add_zero, spatialEnergyAt] at hquantile
  rw [hspatial] at hquantile
  norm_num at hquantile
  have hquantileSet :
      (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2) =
        ∫ u in (0 : ℝ)..1, (q.quantile u - u) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      integral_Icc_eq_integral_Ioc]
  rw [hquantileSet, hquantile]
  have hpoint :
      ∀ z ∈ Ioo (0 : ℝ) 1,
        (q.piecewiseCDF z - z) ^ 2 =
          haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L)) q.nodeCoefficient z ^ 2 := by
    intro z hz
    congr 1
    simpa [hq.total_eq_one] using
      q.cdf_sub_linear_eq_haarCombination hz.1.le hz.2.le
  calc
    (∫ z in (0 : ℝ)..1, (q.piecewiseCDF z - z) ^ 2) =
        ∫ z in (0 : ℝ)..1,
          haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L)) q.nodeCoefficient z ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      exact hpoint
    _ = ∫ z,
          haarCombination (haarNodeLeft (L := L))
            (haarNodeWidth (L := L)) q.nodeCoefficient z ^ 2 :=
      intervalIntegral.integral_eq_integral_of_support_subset
        (haarCombination_sq_support q.nodeCoefficient)
    _ = _ := rfl
end FD1D.DyadicMass
