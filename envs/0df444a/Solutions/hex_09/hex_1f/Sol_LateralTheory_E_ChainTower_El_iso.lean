-- Prove2me | solution 1 for LateralTheory.E.ChainTower.El_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:24.67772+00:00
-- url     : https://prove2.me/submissions/392362a5-43d3-4d1a-b74b-a174f44f26d2

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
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
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution {X Y X' Y' : C} {g : X ⟶ Y} {g' : X' ⟶ Y'} (e : X' ≅ X) (e' : Y' ≅ Y) (w : e.hom ≫ g = g' ≫ e'.hom)
    (M : CochainComplex C ℤ) (k m n : ℤ) (h : El g M k m n) : El g' M k m n := by
  intro α β hβ hα
  have w' : g ≫ e'.inv = e.inv ≫ g' := by
    rw [Iso.comp_inv_eq, Category.assoc, ← w, Iso.inv_hom_id_assoc]
  obtain ⟨a, b, h1, h2⟩ := h (e.inv ≫ α) (e'.inv ≫ β) (by simp [hβ]) (by
    rw [Category.assoc, hα, ← Category.assoc, ← w', Category.assoc])
  refine ⟨e.hom ≫ a, e'.hom ≫ b, by simp [h1], ?_⟩
  rw [← Category.assoc g', ← w, Category.assoc, Category.assoc, ← Preadditive.comp_add, h2, Iso.hom_inv_id_assoc]
end LateralTheory.E.ChainTower
