-- Prove2me | Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
-- name    : FD1D_V5_Process
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:29:29.071144+00:00
-- url     : https://prove2.me/theorems/3b7239cf-0956-5872-8795-fd18544a7317
-- title:
--   Process
-- statement:
--   Definitions and structural lemmas for Process, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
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
import Theorems.hex_c2.hex_fc.Thm_FD1D_DyadicMass_uniformArrivalMass_piecewiseCDF
import Theorems.hex_2a.hex_bc.Thm_FD1D_DyadicMass_uniformArrivalMass_quantile
import Theorems.hex_36.hex_b0.Thm_FD1D_DyadicMass_uniformArrival_mem_dyadicCell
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
import Theorems.hex_7b.hex_17.Thm_FD1D_SupplyConfiguration_canonicalFallback_val
import Theorems.hex_fd.hex_a8.Thm_FD1D_SupplyConfiguration_countState_apply
import Theorems.hex_23.hex_db.Thm_FD1D_SupplyConfiguration_ofCountState_countState
import Theorems.hex_c1.hex_fa.Thm_FD1D_SupplyConfiguration_ofCountState_leafCount
import Theorems.hex_bb.hex_d5.Thm_FD1D_SupplyConfiguration_ofCountState_location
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
import Theorems.hex_c0.hex_65.Thm_FD1D_dyadicCell_subset_unit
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
attribute [local simp] FD1D.DyadicMass.uniformArrivalMass_piecewiseCDF
attribute [local simp] FD1D.DyadicMass.uniformArrivalMass_quantile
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
attribute [local simp] FD1D.SupplyConfiguration.canonicalFallback_val
attribute [local simp] FD1D.SupplyConfiguration.countState_apply
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_countState
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_leafCount
attribute [local simp] FD1D.SupplyConfiguration.ofCountState_location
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


set_option autoImplicit true
namespace FD1D
noncomputable section
open Set MeasureTheory
namespace V5.Dynamics
variable {L m : ℕ}
abbrev stateDyadicMass (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : DyadicMass L :=
  Transport.stateDyadicMass a x
theorem stateDyadicMass_isProbability
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    (stateDyadicMass a x).IsProbability :=
  Transport.stateDyadicMass_isProbability a ha hm x
def selectedSupplyLabel (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) : Fin m :=
  C.selectedSupplyIndex (stateDyadicMass a C.countState) fallback u
def selectedDeletedLeaf (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) : DyadicNode L :=
  C.leaf (selectedSupplyLabel a C fallback u)
def actualStep (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    SupplyConfiguration L m where
  location := Function.update C.location
    (selectedSupplyLabel a C fallback u) v
  leaf := Function.update C.leaf
    (selectedSupplyLabel a C fallback u)
    (DyadicMass.uniformArrivalLeaf L v)
  location_mem_unit := by
    intro j
    by_cases hj : j = selectedSupplyLabel a C fallback u
    · subst j
      simpa using hv
    · simpa [Function.update_of_ne hj] using C.location_mem_unit j
  location_mem_cell := by
    intro j
    by_cases hj : j = selectedSupplyLabel a C fallback u
    · subst j
      simpa using DyadicMass.uniformArrival_mem_dyadicCell L hv
    · simpa [Function.update_of_ne hj] using C.location_mem_cell j
@[simp]
theorem actualStep_location_selected
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m)
    (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    (actualStep a C fallback u v hv).location
        (selectedSupplyLabel a C fallback u) = v := by
  simp [actualStep]
@[simp]
theorem actualStep_leaf_selected
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m)
    (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    (actualStep a C fallback u v hv).leaf
        (selectedSupplyLabel a C fallback u) =
      DyadicMass.uniformArrivalLeaf L v := by
  simp [actualStep]
def actualLeafStep (C : SupplyConfiguration L m) (fallback : Fin m)
    (deleted arrived : DyadicNode L) (v : ℝ)
    (hv : v ∈ dyadicCell arrived) : SupplyConfiguration L m :=
  if h : ∃ j, C.leaf j = deleted then
    { location := Function.update C.location
        (C.representative fallback deleted) v
      leaf := Function.update C.leaf
        (C.representative fallback deleted) arrived
      location_mem_unit := by
        intro j
        by_cases hj : j = C.representative fallback deleted
        · subst j
          simpa using dyadicCell_subset_unit arrived hv
        · simpa [Function.update_of_ne hj] using C.location_mem_unit j
      location_mem_cell := by
        intro j
        by_cases hj : j = C.representative fallback deleted
        · subst j
          simpa using hv
        · simpa [Function.update_of_ne hj] using C.location_mem_cell j }
  else C
def actualStepCost (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) : ℝ :=
  |C.location (selectedSupplyLabel a C fallback u) - u|
def actualStepSquaredCost (a : ℝ) (C : SupplyConfiguration L m)
    (fallback : Fin m) (u : ℝ) : ℝ :=
  (C.location (selectedSupplyLabel a C fallback u) - u) ^ 2
def actualConfigurationCost (a : ℝ) (hm : 0 < m)
    (C : SupplyConfiguration L m) : ℝ :=
  C.expectedActualDistance (stateDyadicMass a C.countState)
    (SupplyConfiguration.canonicalFallback hm)
def actualConfigurationSquaredCost (a : ℝ) (hm : 0 < m)
    (C : SupplyConfiguration L m) : ℝ :=
  Transport.expectedActualSquaredDistance C
    (stateDyadicMass a C.countState)
    (SupplyConfiguration.canonicalFallback hm)
end V5.Dynamics
end
end FD1D


