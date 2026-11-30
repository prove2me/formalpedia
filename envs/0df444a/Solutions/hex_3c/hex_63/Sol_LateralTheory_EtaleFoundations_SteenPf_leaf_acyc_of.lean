-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.leaf_acyc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:48:45.360197+00:00
-- url     : https://prove2.me/submissions/e6e15e04-c941-4953-acdc-499d4d961db2

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
import Theorems.hex_78.hex_f8.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_zero
import Theorems.hex_e4.hex_b1.Thm_LateralTheory_EtaleFoundations_AcycPf_cone_succ
import Theorems.hex_9d.hex_08.Thm_LateralTheory_EtaleFoundations_AcycPf_vertex_zero_apply
import Theorems.hex_70.hex_2b.Thm_LateralTheory_EtaleFoundations_AcycPf_key
import Theorems.hex_47.hex_26.Thm_LateralTheory_EtaleFoundations_AcycPf_deg_H
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_zero
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.cone_succ
attribute [local simp] LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply

set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory.EtaleFoundations.AcycPf
namespace LateralTheory.EtaleFoundations.SteenPf
theorem _root_.solution : LateralTheory.EtaleFoundations.SteenPf.leaf_acyc := by
  intro N k c hdeg hcyc
  refine ⟨H N c, deg_H hdeg, ?_⟩
  have h : ∀ y ∈ c.support, Pr.d N (H N (Finsupp.single y (c y))) + H N (Pr.d N (Finsupp.single y (c y))) =
      Finsupp.single y (c y) := by
    intro y hy
    have hy' := hdeg y hy
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, key y (by omega)]
  have e : Pr.d N (H N c) + H N (Pr.d N c) = c := by
    conv_rhs => rw [← Finsupp.sum_single c]
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h
  rw [hcyc, map_zero, add_zero] at e
  exact e
end LateralTheory.EtaleFoundations.SteenPf
