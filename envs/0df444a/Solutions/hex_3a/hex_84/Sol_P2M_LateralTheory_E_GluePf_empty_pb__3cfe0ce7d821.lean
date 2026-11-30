-- Prove2me | solution 1 for P2M_LateralTheory_E_GluePf_empty_pb__3cfe0ce7d821
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:08.358159+00:00
-- url     : https://prove2.me/submissions/6febf1ce-0c47-44a5-8d70-1d9d171cfdb2

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
import Theorems.hex_90.hex_65.Thm_P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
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



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf
namespace LateralTheory.E.GluePf
theorem _root_.solution {X : Scheme.{0}} (O1 O2 : X.Opens) (hd : ∀ p, p ∈ O1 → p ∉ O2) :
    IsEmpty ((pullback O1.ι O2.ι : Scheme.{0})) := by
  constructor; intro p
  have h := congrArg (fun φ => φ p) (pullback.condition (f := O1.ι) (g := O2.ι))
  simp only [Scheme.Hom.comp_apply] at h
  have a := mem_ι O1 (pullback.fst O1.ι O2.ι p)
  have b := mem_ι O2 (pullback.snd O1.ι O2.ι p)
  rw [← h] at b
  exact hd _ a b
end LateralTheory.E.GluePf
