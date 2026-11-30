-- Prove2me | solution 1 for GlobalTheory.IoEx.restrict_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:38.013735+00:00
-- url     : https://prove2.me/submissions/a35a9f01-407e-4191-bc27-96525ea4e5b6

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficients
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_55.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOneStatement
import Definitions.hex_24.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponentsStatement
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.IoEx
namespace GlobalTheory.IoEx
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (j : R →+* R') {M : ℕ} (hM : 0 < M)
    (φ χ : HahnSeries ℚ R) (C D : HahnSeries ℤ R')
    (hφ : ∀ r : ℚ, φ.coeff r ≠ 0 → (r * (M : ℚ)).den = 1) (hχ : ∀ r : ℚ, χ.coeff r ≠ 0 → (r * (M : ℚ)).den = 1)
    (hC : ∀ r : ℤ, C.coeff r = j (φ.coeff ((r : ℚ) / (M : ℚ))))
    (hD : ∀ r : ℤ, D.coeff r = j (χ.coeff ((r : ℚ) / (M : ℚ)))) (r : ℤ) :
    (C * D).coeff r = j ((φ * χ).coeff ((r : ℚ) / (M : ℚ))) := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  let f : ℤ →+ ℚ := ⟨⟨fun r => (r : ℚ) / (M : ℚ), by simp⟩, fun a b => by push_cast; ring⟩
  have hf : ∀ a b : ℤ, f a ≤ f b ↔ a ≤ b := fun a b =>
    (div_le_div_iff_of_pos_right hM').trans Int.cast_le
  have hi : Function.Injective f := fun a b h => le_antisymm ((hf a b).1 h.le) ((hf b a).1 h.ge)
  let e : HahnSeries ℤ R' →+* HahnSeries ℚ R' := HahnSeries.embDomainRingHom f hi hf
  have he : ∀ (B : HahnSeries ℤ R') (r : ℤ), (e B).coeff ((r : ℚ) / (M : ℚ)) = B.coeff r := fun B r =>
    HahnSeries.embDomain_coeff (f := ⟨⟨f, hi⟩, hf _ _⟩) (a := r)
  have key : ∀ (φ : HahnSeries ℚ R) (C : HahnSeries ℤ R'), (∀ r : ℚ, φ.coeff r ≠ 0 → (r * (M : ℚ)).den = 1) →
      (∀ r : ℤ, C.coeff r = j (φ.coeff ((r : ℚ) / (M : ℚ)))) → φ.map j = e C := by
    intro φ C hφ hC
    ext q
    by_cases hq : q ∈ Set.range f
    · obtain ⟨r, rfl⟩ := hq
      exact (hC r).symm.trans (he C r).symm
    · have h0 : φ.coeff q = 0 := by
        by_contra h
        refine hq ⟨(q * (M : ℚ)).num, ?_⟩
        show (((q * (M : ℚ)).num : ℤ) : ℚ) / (M : ℚ) = q
        rw [(Rat.den_eq_one_iff _).1 (hφ q h), mul_div_cancel_right₀ _ hM'.ne']
      have h1 : (e C).coeff q = 0 := HahnSeries.embDomain_notin_range (f := ⟨⟨f, hi⟩, hf _ _⟩) hq
      rw [h1, HahnSeries.map_coeff, h0, map_zero]
  have hm : (φ * χ).map j = φ.map j * χ.map j := HahnSeries.map_mul (j : R →ₙ+* R')
  rw [← he (C * D) r, map_mul, ← key φ C hφ hC, ← key χ D hχ hD, ← hm, HahnSeries.map_coeff]
end GlobalTheory.IoEx
