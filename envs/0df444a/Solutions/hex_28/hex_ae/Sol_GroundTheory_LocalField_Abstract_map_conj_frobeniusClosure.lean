-- Prove2me | solution 1 for GroundTheory.LocalField.Abstract.map_conj_frobeniusClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:55:29.62681+00:00
-- url     : https://prove2.me/submissions/d497c675-f5b2-452f-afc2-551c98d3b0f9

import Mathlib
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Theorems.hex_1c.hex_fa.Thm_GroundTheory_LocalField_Abstract_isClosed_map_conj
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_aa.hex_09.Thm_GroundTheory_LocalField_Abstract_frobeniusClosure_le
import Theorems.hex_c1.hex_05.Thm_GroundTheory_LocalField_Abstract_isClosed_frobeniusClosure
import Theorems.hex_16.hex_50.Thm_GroundTheory_LocalField_Abstract_le_frobeniusClosure
import Theorems.hex_6e.hex_cc.Thm_GroundTheory_LocalField_Abstract_mem_frobeniusClosure_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger
variable {G : Type*} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.LocalField.Abstract
theorem _root_.solution (d : G →* Multiplicative ℤ̂) (L : Subgroup G) (x ρ : G) :
    (frobeniusClosure d L x).map (MulAut.conj ρ).toMonoidHom =
      frobeniusClosure d (L.map (MulAut.conj ρ).toMonoidHom) (ρ * x * ρ⁻¹) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine frobeniusClosure_le ?_ ?_ ?_
    · exact isClosed_frobeniusClosure.preimage
        ((continuous_const.mul continuous_id).mul continuous_const)
    · exact mem_frobeniusClosure_self
    · intro y hy
      obtain ⟨hyL, hyk⟩ := Subgroup.mem_inf.1 hy
      rw [Subgroup.mem_comap]
      refine le_frobeniusClosure (Subgroup.mem_inf.2 ⟨⟨y, hyL, rfl⟩, ?_⟩)
      rw [MonoidHom.mem_ker] at hyk ⊢
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [map_conj_apply, hyk]
  · refine frobeniusClosure_le (isClosed_map_conj isClosed_frobeniusClosure ρ)
      ⟨x, mem_frobeniusClosure_self, rfl⟩ ?_
    intro y hy
    obtain ⟨hyL, hyk⟩ := Subgroup.mem_inf.1 hy
    rw [mem_map_conj] at hyL ⊢
    refine le_frobeniusClosure (Subgroup.mem_inf.2 ⟨hyL, ?_⟩)
    rw [MonoidHom.mem_ker] at hyk ⊢
    have h : ρ⁻¹ * y * ρ = ρ⁻¹ * y * ρ⁻¹⁻¹ := by rw [inv_inv]
    rw [h, map_conj_apply, hyk]
end GroundTheory.LocalField.Abstract
