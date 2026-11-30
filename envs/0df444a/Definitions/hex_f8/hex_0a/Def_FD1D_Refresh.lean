-- Prove2me | Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
-- name    : FD1D_Refresh
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:37:22.084681+00:00
-- url     : https://prove2.me/theorems/f80ac572-4fdc-44cb-a498-c86222bcf051
-- title:
--   Refresh
-- statement:
--   Definitions and structural lemmas for Refresh, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean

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
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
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
namespace FD1D
noncomputable section
open scoped BigOperators
def refreshAssignment {ι : Type*} {m : ℕ}
    (initial replenishment : Assignment ι m) (k : ℕ) :
    Assignment ι m :=
  fun j => if j.val < k then replenishment j else initial j
@[simp]
theorem refreshAssignment_zero {ι : Type*} {m : ℕ}
    (initial replenishment : Assignment ι m) :
    refreshAssignment initial replenishment 0 = initial := by
  funext j
  simp [refreshAssignment]
@[simp]
theorem refreshAssignment_at_card {ι : Type*} {m : ℕ}
    (initial replenishment : Assignment ι m) :
    refreshAssignment initial replenishment m = replenishment := by
  funext j
  simp [refreshAssignment, j.isLt]
def refreshState {L m : ℕ}
    (initial replenishment : DyadicAssignment L m) (k : ℕ) :
    InventoryState (DyadicNode L) m :=
  assignmentState (refreshAssignment initial replenishment k)
@[simp]
theorem refreshState_zero {L m : ℕ}
    (initial replenishment : DyadicAssignment L m) :
    refreshState initial replenishment 0 = assignmentState initial := by
  simp [refreshState]
@[simp]
theorem refreshState_at_card {L m : ℕ}
    (initial replenishment : DyadicAssignment L m) :
    refreshState initial replenishment m =
      assignmentState replenishment := by
  simp [refreshState]
structure RefreshSupply (L m : ℕ) where
  location : Fin m → ℝ
  leaf : DyadicAssignment L m
  location_mem_unit :
    ∀ j, location j ∈ Set.Icc (0 : ℝ) 1
structure ReplenishmentCoordinates (L m : ℕ) where
  location : DyadicAssignment L m → Fin m → ℝ
  location_mem_unit :
    ∀ ω j, location ω j ∈ Set.Icc (0 : ℝ) 1
namespace ReplenishmentCoordinates
def supply {L m : ℕ} (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m) : RefreshSupply L m where
  location := R.location ω
  leaf := ω
  location_mem_unit := R.location_mem_unit ω
@[simp]
theorem supply_location {L m : ℕ} (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m) (j : Fin m) :
    (R.supply ω).location j = R.location ω j :=
  rfl
@[simp]
theorem supply_leaf {L m : ℕ} (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m) :
    (R.supply ω).leaf = ω :=
  rfl
end ReplenishmentCoordinates
namespace RefreshSupply
def countState {L m : ℕ} (C : RefreshSupply L m) :
    InventoryState (DyadicNode L) m :=
  assignmentState C.leaf
def refresh {L m : ℕ} (initial replenishment : RefreshSupply L m)
    (k : ℕ) : RefreshSupply L m where
  location :=
    refreshAssignment initial.location replenishment.location k
  leaf :=
    refreshAssignment initial.leaf replenishment.leaf k
  location_mem_unit := by
    intro j
    by_cases hj : j.val < k
    · simpa [refreshAssignment, hj] using
        replenishment.location_mem_unit j
    · simpa [refreshAssignment, hj] using
        initial.location_mem_unit j
end RefreshSupply
def refreshCountLaw {L m : ℕ} (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m) (k : ℕ) :
    FiniteLaw (InventoryState (DyadicNode L) m) :=
  (FiniteLaw.uniform : FiniteLaw (DyadicAssignment L m)).map
    (fun ω => (initial.refresh (R.supply ω) k).countState)
def scheduledInitializationStepCost {L m : ℕ}
    (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m)
    (demand : Fin m → ℝ) (j : Fin m) : ℝ :=
  |demand j -
    (initial.refresh (R.supply ω) j.val).location j|
def initializationMatchingCost {L m : ℕ}
    (initial : RefreshSupply L m) (demand : Fin m → ℝ) : ℝ :=
  ∑ j, |demand j - initial.location j|
end
end FD1D


