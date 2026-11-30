-- Prove2me | solution 1 for LateralTheory.E.ChainTower.sub_iff_Rl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:29.035548+00:00
-- url     : https://prove2.me/submissions/3b1bcad7-6371-44af-ac34-e6dd459e19f0

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_a2.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_iff
import Theorems.hex_77.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_zero_iff
import Theorems.hex_91.hex_05.Thm_LateralTheory_E_LeafRelPf_eq_desc
import Theorems.hex_f3.hex_f7.Thm_LateralTheory_E_LeafRelPf_sub_iff
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_c9.hex_f6.Thm_P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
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
theorem _root_.solution {A B : CochainComplex C ℤ} (φ : A ⟶ B) [HomologicalComplex.HasHomotopyCofiber φ]
    (M : CochainComplex C ℤ) (k m n : ℤ) (hk : k + 1 = m) (hm : m + 1 = n) :
    Subsingleton (CohomologyClass (mappingCone φ) M n) ↔ Rl φ M k m n := by
  rw [sub_iff M _ n m hm]
  constructor
  · intro h α β hβ hα
    obtain ⟨y, hy⟩ := h (mappingCone.descCochain φ α (n.negOnePow • β) hm) (by
      rw [δ_desc' _ _ _ _ _ _ rfl, desc_eq_zero_iff]
      refine ⟨?_, by rw [δ_units_smul, hβ, smul_zero]⟩
      rw [hα, Cochain.comp_units_smul, smul_smul, Int.negOnePow_succ, neg_mul, Int.units_mul_self]
      simp)
    rw [eq_desc φ M hk y, δ_desc' _ _ _ _ _ _ hm, desc_eq_iff] at hy
    obtain ⟨h1, h2⟩ := hy
    refine ⟨(mappingCone.inl φ).comp y (show -1 + m = k by omega),
      n.negOnePow • (Cochain.ofHom (mappingCone.inr φ)).comp y (zero_add m), ?_, ?_⟩
    · rw [δ_units_smul, h2, smul_smul, Int.units_mul_self, one_smul]
    · rw [Cochain.comp_units_smul]; exact h1
  · intro h z hz
    have hzd := eq_desc φ M hm z
    set α := (mappingCone.inl φ).comp z (show -1 + n = m by omega)
    set β := (Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add n)
    rw [hzd, δ_desc' _ _ _ _ _ _ rfl, desc_eq_zero_iff] at hz
    obtain ⟨hX, hY⟩ := hz
    obtain ⟨a, b, h1, h2⟩ := h α (n.negOnePow • β) (by rw [δ_units_smul, hY, smul_zero]) (by
      rw [eq_neg_of_add_eq_zero_left hX, Cochain.comp_units_smul, Int.negOnePow_succ]
      simp)
    refine ⟨mappingCone.descCochain φ a (n.negOnePow • b) hk, ?_⟩
    rw [δ_desc' _ _ _ _ _ _ hm, hzd, desc_eq_iff]
    constructor
    · rw [Cochain.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, h2]
    · rw [δ_units_smul, h1, smul_smul, Int.units_mul_self, one_smul]
end LateralTheory.E.ChainTower
