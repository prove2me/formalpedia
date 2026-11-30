-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.cokPO_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:56:12.258705+00:00
-- url     : https://prove2.me/submissions/01268337-0399-49f2-8392-e6c7f58497a1

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
import Theorems.hex_a2.hex_5a.Thm_LateralTheory_CohomologicalPurity_cokPO_iso
import Theorems.hex_56.hex_e5.Thm_LateralTheory_CohomologicalPurity_cokMap_comp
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
variable {C : Type*} [Category C] [Abelian C]
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution {A' B' Q' A B Q : C} (f' : A' ⟶ B') (l' r' : B' ⟶ Q') (h' : IsPushout f' f' l' r')
    (f : A ⟶ B) (l r : B ⟶ Q) (h : IsPushout f f l r) (a : A' ⟶ A) (b : B' ⟶ B) (m : Q' ⟶ Q)
    (w : f' ≫ b = a ≫ f) (wl : l' ≫ m = b ≫ l) (wr : r' ≫ m = b ≫ r)
    (hi : IsIso (cokernel.map f' f a b w)) : IsIso (cokernel.map r' r b m wr) := by
  have := cokPO_iso f' l' r' h'
  have := cokPO_iso f l r h
  have e : cokernel.map f' r' f' l' h'.w ≫ cokernel.map r' r b m wr =
      cokernel.map f' f a b w ≫ cokernel.map f r f l h.w := by
    rw [cokMap_comp, cokMap_comp]; ext; simp [wl]
  have : cokernel.map r' r b m wr = inv (cokernel.map f' r' f' l' h'.w) ≫
      (cokernel.map f' f a b w ≫ cokernel.map f r f l h.w) := by rw [← e]; simp
  rw [this]; infer_instance
end LateralTheory.CohomologicalPurity
