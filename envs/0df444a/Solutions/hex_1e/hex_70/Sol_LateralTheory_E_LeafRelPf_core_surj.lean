-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.core_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:38.852163+00:00
-- url     : https://prove2.me/submissions/af69e88f-b134-43a7-9ea7-9a07cd372d15

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_c9.hex_f6.Thm_P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
import Theorems.hex_a2.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_iff
import Theorems.hex_50.hex_2f.Thm_LateralTheory_E_LeafRelPf_desc_zero
import Theorems.hex_91.hex_05.Thm_LateralTheory_E_LeafRelPf_eq_desc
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
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRelPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {A B : CochainComplex C ℤ} (φ : A ⟶ B)
  [HomologicalComplex.HasHomotopyCofiber φ] (M : CochainComplex C ℤ)
namespace LateralTheory.E.LeafRelPf
theorem _root_.solution (d p : ℤ) (hp : p + 1 = d)
    (hE : ∀ z : Cochain (mappingCone φ) M (d + 1), δ (d + 1) (d + 1 + 1) z = 0 →
      ∃ y : Cochain (mappingCone φ) M d, δ d (d + 1) y = z)
    (a : Cochain A M d) (ha : δ d (d + 1) a = 0) : ∃ (c : Cochain B M d) (e : Cochain A M p),
      δ d (d + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add d) + δ p d e := by
  obtain ⟨y, hy⟩ := hE (mappingCone.descCochain φ a 0 rfl) (by
    rw [δ_desc' _ _ _ _ _ _ rfl]
    simp [ha, desc_zero])
  rw [eq_desc φ M hp y, δ_desc' _ _ _ _ _ _ rfl, desc_eq_iff] at hy
  obtain ⟨h1, h2⟩ := hy
  refine ⟨(d + 1).negOnePow • (Cochain.ofHom (mappingCone.inr φ)).comp y (zero_add d),
    (mappingCone.inl φ).comp y (show -1 + d = p by omega), by simp [h2], ?_⟩
  rw [← h1, Cochain.comp_units_smul, add_comm]
end LateralTheory.E.LeafRelPf
