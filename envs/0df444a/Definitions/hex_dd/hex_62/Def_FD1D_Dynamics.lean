-- Prove2me | Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
-- name    : FD1D_Dynamics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T05:52:06.383339+00:00
-- url     : https://prove2.me/theorems/dd620bcb-0529-4ec3-b18d-6399a1107aff
-- title:
--   Dynamics
-- statement:
--   Definitions and structural lemmas for Dynamics, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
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
import Theorems.hex_62.hex_f3.Thm_FD1D_HierarchicalPolicy_deletionMass_eq_count_mul_hazard
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_13.hex_25.Thm_FD1D_HierarchicalPolicy_hazard_pos
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_2f.hex_ae.Thm_FD1D_HierarchicalPolicy_leaf_deletionMass_eq_zero_of_count_eq_zero
import Theorems.hex_f8.hex_e5.Thm_FD1D_HierarchicalPolicy_leaf_deletionMass_nonneg
import Theorems.hex_b5.hex_71.Thm_FD1D_HierarchicalPolicy_sum_leaf_deletionMass
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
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
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.weightedLevel_zero


set_option autoImplicit true
namespace FD1D
noncomputable section
open scoped BigOperators
namespace HierarchicalDynamics
variable {L m : ℕ}
def leafInventory (x : InventoryState (DyadicNode L) m) :
    LeafInventory L m where
  count := x.1
  total_count := x.2
def aggregatedInventory (x : InventoryState (DyadicNode L) m) :
    AggregatedInventory L m :=
  (leafInventory x).aggregate
@[simp] theorem leafInventory_count
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (leafInventory x).count w = x.1 w :=
  rfl
@[simp] theorem aggregatedInventory_leaf_count
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (aggregatedInventory x).count L w = x.1 w := by
  change ((leafInventory x).aggregate).count L w = x.1 w
  rw [(leafInventory x).aggregate.count_leaf]
  rfl
def deletionRule (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    DeletionRule (DyadicNode L) m where
  prob x w :=
    HierarchicalPolicy.deletionMass (aggregatedInventory x) a L w
  nonneg x w :=
    HierarchicalPolicy.leaf_deletionMass_nonneg
      (aggregatedInventory x) ha hm w
  empty x w hw :=
    HierarchicalPolicy.leaf_deletionMass_eq_zero_of_count_eq_zero
      (aggregatedInventory x) a w (by simpa using hw)
  occupied_pos x w hw := by
    rw [HierarchicalPolicy.deletionMass_eq_count_mul_hazard]
    exact mul_pos (by
      rw [aggregatedInventory_leaf_count]
      exact_mod_cast hw)
      (HierarchicalPolicy.hazard_pos
        (aggregatedInventory x) ha hm L le_rfl w)
  sum_prob x :=
    HierarchicalPolicy.sum_leaf_deletionMass
      (aggregatedInventory x) ha hm
def kernel (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    FiniteKernel (InventoryState (DyadicNode L) m) :=
  (deletionRule a ha hm).kernel
def inventoryDeficit
    {ι : Type*} [Fintype ι] {m : ℕ}
    (x y : InventoryState ι m) : ℕ :=
  ∑ i, (y.1 i - x.1 i)
def deletionMarginal
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) : ℝ :=
  ∑ w ∈ leafBlock hdL v, (deletionRule a ha hm).prob x w
def arrivalMarginal {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) : ℝ :=
  ∑ _w ∈ leafBlock hdL v,
    (1 / Fintype.card (DyadicNode L) : ℝ)
def inBlock {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) : Bool :=
  decide (i ∈ S)
def countLabel (x : InventoryState (DyadicNode L) m) :
    ∀ d, DyadicNode d → ℕ :=
  (aggregatedInventory x).count
def deletionLabel (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    ∀ d, DyadicNode d → ℝ :=
  HierarchicalPolicy.deletionMass (aggregatedInventory x) a
def hazardLabel (a : ℝ) (x : InventoryState (DyadicNode L) m) :
    ∀ d, DyadicNode d → ℝ :=
  HierarchicalPolicy.hazard (aggregatedInventory x) a
def statePotential (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  globalHarmonicPotential L a (countLabel x)
def stateDrift (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  potentialDrift L a (countLabel x) (deletionLabel a x)
def stateRemainder (a : ℝ)
    (x : InventoryState (DyadicNode L) m) : ℝ :=
  potentialRemainder L a (countLabel x) (deletionLabel a x)
def stateHazardEnergy (a : ℝ)
    (x : InventoryState (DyadicNode L) m) (d : ℕ) : ℝ :=
  hazardEnergy (hazardLabel a x) d
end HierarchicalDynamics
end
end FD1D


