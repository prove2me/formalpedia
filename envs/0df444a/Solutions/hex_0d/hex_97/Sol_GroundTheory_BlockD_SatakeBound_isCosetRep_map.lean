-- Prove2me | solution 1 for GroundTheory.BlockD.SatakeBound.isCosetRep_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:44.299665+00:00
-- url     : https://prove2.me/submissions/73fbc1ee-0eeb-4188-a579-154467f9aac6

import Mathlib
import Definitions.hex_b0.hex_17.Def_Formalism_UnipotentAdelicQuotients_ThmBInSatake
import Definitions.hex_dc.hex_5b.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundGroup
import Definitions.hex_9f.hex_43.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundReps
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.SatakeBound
open HeckeCharacterZeroLocus.ThmBIn
variable {G : Type} [Group G] {K : Subgroup G} {α : G} {R : Finset G}
namespace GroundTheory.BlockD.SatakeBound
theorem _root_.solution (h : IsCosetRep (K : Set G) α R) (φ : G ≃* G) (hφ : ∀ g, φ g ∈ K ↔ g ∈ K) :
    IsCosetRep (K : Set G) (φ α) (R.map φ.toEquiv.toEmbedding) := by
  classical
  have hφs : ∀ g, φ.symm g ∈ K ↔ g ∈ K := fun g => by
    rw [← hφ (φ.symm g), MulEquiv.apply_symm_apply]
  obtain ⟨hR, hx⟩ := h
  refine ⟨fun γ hγ => ?_, fun x hx' => ?_⟩
  · obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_map.1 hγ
    obtain ⟨a, ha, b, hb, rfl⟩ := hR γ₀ hγ₀
    exact ⟨φ a, (hφ a).2 ha, φ b, (hφ b).2 hb, by simp [map_mul]⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have hy : ∃ k₁ ∈ (K : Set G), ∃ k₂ ∈ (K : Set G), φ.symm (a * φ α * b) = k₁ * α * k₂ :=
      ⟨φ.symm a, (hφs a).2 ha, φ.symm b, (hφs b).2 hb, by simp [map_mul]⟩
    obtain ⟨γ₀, ⟨hγ₀, hγK⟩, huniq⟩ := hx _ hy
    refine ⟨φ γ₀, ⟨Finset.mem_map_of_mem _ hγ₀, ?_⟩, ?_⟩
    · have := (hφ (γ₀⁻¹ * φ.symm (a * φ α * b))).2 hγK
      simpa [map_mul, map_inv] using this
    · rintro γ ⟨hγ, hγK'⟩
      obtain ⟨γ₁, hγ₁, rfl⟩ := Finset.mem_map.1 hγ
      have h1 : γ₁⁻¹ * φ.symm (a * φ α * b) ∈ K := by
        rw [← hφ]
        simpa [map_mul, map_inv] using hγK'
      have : γ₁ = γ₀ := huniq γ₁ ⟨hγ₁, h1⟩
      rw [this]
      rfl
end GroundTheory.BlockD.SatakeBound
