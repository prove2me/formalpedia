-- Prove2me | solution 1 for LateralTheory.E.LeafRelPf.core_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:39:01.017908+00:00
-- url     : https://prove2.me/submissions/2e99085e-6556-420e-b7cf-0b0407eebe69

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_c9.hex_f6.Thm_P2M_LateralTheory_E_LeafRelPf___desc__574c0f439471
import Theorems.hex_a2.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_iff
import Theorems.hex_77.hex_ae.Thm_LateralTheory_E_LeafRelPf_desc_eq_zero_iff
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
theorem _root_.solution (p k : ℤ) (hk : k + 1 = p)
    (hI : ∀ b : Cochain B M (p + 1), δ (p + 1) (p + 1 + 1) b = 0 → ∀ g : Cochain A M p,
      δ p (p + 1) g = (Cochain.ofHom φ).comp b (zero_add _) → ∃ y : Cochain B M p, δ p (p + 1) y = b)
    (hS : ∀ a : Cochain A M p, δ p (p + 1) a = 0 → ∃ (c : Cochain B M p) (e : Cochain A M k),
      δ p (p + 1) c = 0 ∧ a = (Cochain.ofHom φ).comp c (zero_add p) + δ k p e)
    (z : Cochain (mappingCone φ) M (p + 1)) (hz : δ (p + 1) (p + 1 + 1) z = 0) :
    ∃ y : Cochain (mappingCone φ) M p, δ p (p + 1) y = z := by
  have hzd := eq_desc φ M (rfl : p + 1 = p + 1) z
  set α := (mappingCone.inl φ).comp z (show -1 + (p + 1) = p by omega)
  set β := (Cochain.ofHom (mappingCone.inr φ)).comp z (zero_add (p + 1))
  rw [hzd, δ_desc' _ _ _ _ _ _ rfl, desc_eq_zero_iff] at hz
  obtain ⟨hX, hY⟩ := hz
  obtain ⟨β'', hβ''⟩ := hI β hY (-((p + 1 + 1).negOnePow • α)) (by
    rw [δ_neg, δ_units_smul, eq_neg_of_add_eq_zero_left hX, smul_neg, neg_neg, smul_smul,
      Int.units_mul_self, one_smul])
  obtain ⟨c, e, hc, he⟩ := hS (α + (p + 1 + 1).negOnePow • (Cochain.ofHom φ).comp β'' (zero_add p)) (by
    rw [δ_add, δ_units_smul, δ_ofHom_comp, hβ'', hX])
  refine ⟨mappingCone.descCochain φ e (β'' + (p + 1).negOnePow • c) hk, ?_⟩
  rw [δ_desc' _ _ _ _ _ _ rfl, hzd, desc_eq_iff]
  constructor
  · rw [Cochain.comp_add, Cochain.comp_units_smul, smul_add, smul_smul, Int.units_mul_self, one_smul]
    have he' : δ k p e = α + (p + 1 + 1).negOnePow • (Cochain.ofHom φ).comp β'' (zero_add p) -
        (Cochain.ofHom φ).comp c (zero_add p) := by rw [he]; abel
    rw [he', Int.negOnePow_succ (p + 1)]
    simp only [Units.neg_smul]
    abel
  · rw [δ_add, δ_units_smul, hβ'', hc, smul_zero, add_zero]
end LateralTheory.E.LeafRelPf
