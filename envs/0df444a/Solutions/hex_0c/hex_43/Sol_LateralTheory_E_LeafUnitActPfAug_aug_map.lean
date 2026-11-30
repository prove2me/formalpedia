-- Prove2me | solution 1 for LateralTheory.E.LeafUnitActPfAug.aug_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:58:55.414275+00:00
-- url     : https://prove2.me/submissions/75372761-a72a-40fb-aade-099e142d5a71

import Definitions.hex_1c.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPf
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitActPfAug
namespace LateralTheory.E.LeafUnitActPfAug
theorem _root_.solution (q : ℕ) {A B : CommRingCat.{0}} (f : A ⟶ B) (x : (twF q 0).obj A) :
    aug q B (((twF q 0).map f).hom x) = aug q A x := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    change aug q B (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map f.hom) y)) = aug q A (Submodule.Quotient.mk y)
    simp only [aug, Submodule.liftQ_apply, sumC]
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [Finsupp.mapDomain_add, hu, hv]
    | single p c => simp [Finsupp.mapDomain_single]
end LateralTheory.E.LeafUnitActPfAug
