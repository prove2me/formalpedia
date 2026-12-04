-- Prove2me | solution 1 for GlobalTheory.LFun.rep_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:19:14.072157+00:00
-- url     : https://prove2.me/submissions/6790cfd6-0d6d-400c-a41f-b70adf0e22c3

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
namespace GlobalTheory.LFun
theorem _root_.solution {G H : Type} [Group G] [Group H] [DecidableEq G] (ι : H →* G) (hι : Function.Injective ι)
    {K : Subgroup H} {KS : Set G} (hK : ∀ g, g ∈ KS ↔ ∃ k ∈ K, ι k = g) {a : H} {R : Finset H}
    (h1 : ∀ γ ∈ R, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * a * k₂)
    (h2 : ∀ x, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * a * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ K) :
    (∀ γ ∈ R.image ι, ∃ k₁ ∈ KS, ∃ k₂ ∈ KS, γ = k₁ * ι a * k₂) ∧
      ∀ x, (∃ k₁ ∈ KS, ∃ k₂ ∈ KS, x = k₁ * ι a * k₂) → ∃! γ, γ ∈ R.image ι ∧ γ⁻¹ * x ∈ KS := by
  have hK' : ∀ k, ι k ∈ KS ↔ k ∈ K := fun k =>
    (hK _).trans ⟨fun ⟨k', h, e⟩ => hι e ▸ h, fun h => ⟨k, h, rfl⟩⟩
  constructor
  · intro γ hγ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hγ
    obtain ⟨k₁, m₁, k₂, m₂, rfl⟩ := h1 y hy
    exact ⟨_, (hK' _).2 m₁, _, (hK' _).2 m₂, by rw [map_mul, map_mul]⟩
  · rintro _ ⟨k₁, m₁, k₂, m₂, rfl⟩
    obtain ⟨l₁, g₁, rfl⟩ := (hK _).1 m₁
    obtain ⟨l₂, g₂, rfl⟩ := (hK _).1 m₂
    obtain ⟨γ, ⟨hγ, h⟩, hu⟩ := h2 _ ⟨l₁, g₁, l₂, g₂, rfl⟩
    rw [← map_mul, ← map_mul]
    refine ⟨ι γ, ⟨Finset.mem_image_of_mem _ hγ, ?_⟩, ?_⟩
    · rw [← map_inv, ← map_mul]
      exact (hK' _).2 h
    · rintro z ⟨hz, h'⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      rw [← map_inv, ← map_mul] at h'
      rw [hu y ⟨hy, (hK' _).1 h'⟩]
end GlobalTheory.LFun
