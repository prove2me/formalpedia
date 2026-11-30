-- Prove2me | solution 1 for FD1D.finite_average_expected_cost_le_six
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:32:40.24368+00:00
-- url     : https://prove2.me/submissions/a6b79f89-03a3-4ffc-9e09-f3fc54f464bc

import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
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
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_e5.hex_5d.Thm_FD1D_HierarchicalDynamics_finite_average_expected_hazard_bound
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_21.hex_63.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_root_le
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_dc.hex_fb.Thm_FD1D_assignmentCount_perm
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_fe.hex_c7.Thm_FD1D_inventoryStatePerm_count
import Theorems.hex_a4.hex_87.Thm_FD1D_inventoryStatePerm_image_count
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_eb.hex_84.Thm_FD1D_one_div_leafCount_le_two_mul_parameterA_div
import Theorems.hex_09.hex_f2.Thm_FD1D_parameterA_cast_ge_treeDepth
import Theorems.hex_98.hex_a3.Thm_FD1D_parameterA_cast_pos
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_f3.hex_64.Thm_FD1D_refreshedLaw_mass
import Theorems.hex_d7.hex_79.Thm_FD1D_transient_cost_le_six
import Theorems.hex_ac.hex_fc.Thm_FD1D_two_hundred_mul_log_one_add_le_parameterA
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
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.assignmentCount_perm
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.inventoryStatePerm_count
attribute [local simp] FD1D.inventoryStatePerm_image_count
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.refreshedLaw_mass
attribute [local simp] FD1D.weightedLevel_zero



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
namespace FD1D
theorem _root_.solution
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T)
    (cost : ℕ →
      InventoryState (DyadicNode (treeDepth m)) m → ℝ)
    (htransport :
      (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect (cost t)) / (T : ℝ) ≤
        1 / (leafCount m : ℝ) +
          (parameterA m : ℝ) / Real.sqrt 6 *
            Real.sqrt
              ((∑ t ∈ Finset.range T,
                  (refreshedIterate m hm t).expect
                    (parameterizedHazardEnergy m)) / (T : ℝ) -
                1 / (m : ℝ) ^ 2)) :
    (∑ t ∈ Finset.range T,
        (refreshedIterate m hm t).expect (cost t)) / (T : ℝ) ≤
      6 * (parameterA m : ℝ) / (m : ℝ) := by
  have hmpos : 0 < m := by omega
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hTpos : 0 < T := by
    have : 0 < m ^ 2 := pow_pos hmpos 2
    omega
  have hTreal : (m : ℝ) ^ 2 ≤ (T : ℝ) := by
    exact_mod_cast hT
  have hTrealPos : 0 < (T : ℝ) := by exact_mod_cast hTpos
  have ha : 0 < (parameterA m : ℝ) :=
    parameterA_cast_pos hm
  have hHazard :
      (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (parameterizedHazardEnergy m)) / (T : ℝ) ≤
        206 / (3 * (m : ℝ) ^ 2) + 1 / (T : ℝ) := by
    change
      (∑ t ∈ Finset.range T,
          ((parameterizedKernel m hm).iterate t
            (refreshedLaw (treeDepth m) m)).expect
              (fun x =>
                HierarchicalDynamics.stateHazardEnergy
                  (parameterA m : ℝ) x (treeDepth m))) / (T : ℝ) ≤
        206 / (3 * (m : ℝ) ^ 2) + 1 / (T : ℝ)
    simpa [parameterizedKernel] using
      (HierarchicalDynamics.finite_average_expected_hazard_bound
        (L := treeDepth m) (m := m)
        (a := (parameterA m : ℝ))
        ha hmpos
        (parameterA_cast_ge_treeDepth hm)
        (two_hundred_mul_log_one_add_le_parameterA hm)
        (refreshedLaw (treeDepth m) m) T hTpos)
  have hRootPoint :
      ∀ x : InventoryState (DyadicNode (treeDepth m)) m,
        1 / (m : ℝ) ^ 2 ≤ parameterizedHazardEnergy m x := by
    intro x
    simpa [parameterizedHazardEnergy] using
      (HierarchicalDynamics.stateHazardEnergy_root_le
        (L := treeDepth m) (m := m)
        (a := (parameterA m : ℝ)) ha x)
  have hRootAt (t : ℕ) :
      1 / (m : ℝ) ^ 2 ≤
        (refreshedIterate m hm t).expect
          (parameterizedHazardEnergy m) := by
    calc
      1 / (m : ℝ) ^ 2 =
          (refreshedIterate m hm t).expect
            (fun _ => 1 / (m : ℝ) ^ 2) :=
        ((refreshedIterate m hm t).expect_const _).symm
      _ ≤ (refreshedIterate m hm t).expect
          (parameterizedHazardEnergy m) :=
        (refreshedIterate m hm t).expect_mono hRootPoint
  have hRootSum :
      ∑ t ∈ Finset.range T, (1 / (m : ℝ) ^ 2) ≤
        ∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (parameterizedHazardEnergy m) := by
    apply Finset.sum_le_sum
    intro t ht
    exact hRootAt t
  have hRoot :
      1 / (m : ℝ) ^ 2 ≤
        (∑ t ∈ Finset.range T,
            (refreshedIterate m hm t).expect
              (parameterizedHazardEnergy m)) / (T : ℝ) := by
    apply (le_div_iff₀ hTrealPos).2
    simpa [mul_comm] using hRootSum
  exact transient_cost_le_six
    (a := (parameterA m : ℝ))
    (m := (m : ℝ)) (T := (T : ℝ))
    (H :=
      (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect
            (parameterizedHazardEnergy m)) / (T : ℝ))
    (cell := 1 / (leafCount m : ℝ))
    (cost :=
      (∑ t ∈ Finset.range T,
          (refreshedIterate m hm t).expect (cost t)) / (T : ℝ))
    ha.le hmreal hTreal
    (one_div_leafCount_le_two_mul_parameterA_div hm)
    hRoot hHazard htransport
end FD1D
