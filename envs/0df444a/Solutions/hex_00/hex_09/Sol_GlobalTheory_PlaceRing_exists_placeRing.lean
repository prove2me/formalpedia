-- Prove2me | solution 1 for GlobalTheory.PlaceRing.exists_placeRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:18:22.870079+00:00
-- url     : https://prove2.me/submissions/92134414-5ff2-4409-b8e4-ab4e6b0f04ba

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_ad.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulEqZeroOfToCompletion
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
import Theorems.hex_72.hex_41.Thm_GlobalTheory_PlaceRing_mem_maximalIdeal_iff_norm_lt
import Theorems.hex_13.hex_ba.Thm_GlobalTheory_PlaceRing_natCast_mem_maximalIdeal
import Theorems.hex_07.hex_9a.Thm_GlobalTheory_PlaceRing_exists_padicInt_hom
import Theorems.hex_fb.hex_fa.Thm_GlobalTheory_PlaceRing_faithfulSMul_Ow
import Theorems.hex_aa.hex_6c.Thm_GlobalTheory_EigenLieCompare_exists_isPlaceIdem
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_EigenLieCompare_exists_toCompletion
import Theorems.hex_8c.hex_c6.Thm_GlobalTheory_EigenLieCompare_mem_iff_algebraMap
import Theorems.hex_d7.hex_8c.Thm_GlobalTheory_EigenLieCompare_mul_eq_zero_of_toCompletion
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_EigenLieCompare_tauExt_eq_one
import Theorems.hex_1f.hex_3b.Thm_GlobalTheory_EigenLieCompare_tauExt_toPadic
import Theorems.hex_7e.hex_dd.Thm_GlobalTheory_EigenLieCompare_toCompletion_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceRing
open IsDedekindDomain NumberField ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen GlobalTheory.EigenLieCompare
namespace GlobalTheory.PlaceRing
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] (τ₀ : NumberField.RingOfIntegers E →+* 𝓞_ℂ_[p]), ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsDiscreteValuationRing Λ) (_ : Algebra ℤ_[p] Λ) (_ : Module.Finite ℤ_[p] Λ) (_ : FaithfulSMul ℤ_[p] Λ) (π : ℤ_[p] ⊗[ℤ] NumberField.RingOfIntegers E →ₐ[ℤ_[p]] Λ) (e : ℤ_[p] ⊗[ℤ] NumberField.RingOfIntegers E) (t₀ : Λ →+* 𝓞_ℂ_[p]), IsIdempotentElem e ∧ Function.Surjective π ∧ RingHom.ker π = Ideal.span {1 - e} ∧ (∀ a, t₀ (π (1 ⊗ₜ a)) = τ₀ a) ∧ ∀ τ : NumberField.RingOfIntegers E →+* 𝓞_ℂ_[p], (∀ a, ‖(τ a : ℂ_[p])‖ < 1 ↔ ‖(τ₀ a : ℂ_[p])‖ < 1) → ∃ t : Λ →+* 𝓞_ℂ_[p], ∀ a, t (π (1 ⊗ₜ a)) = τ a := by
  intro E _ _ p _ τ₀
  obtain ⟨φ⟩ := exists_padicInt_hom p
  letI : Algebra ℤ_[p] 𝓞_ℂ_[p] := φ.toAlgebra
  have hpP : (p : 𝓞 E) ∈ (IsLocalRing.maximalIdeal 𝓞_ℂ_[p]).comap τ₀ := by
    rw [Ideal.mem_comap, map_natCast]
    exact natCast_mem_maximalIdeal p
  obtain ⟨w, hwP⟩ : ∃ w : HeightOneSpectrum (𝓞 E),
      w.asIdeal = (IsLocalRing.maximalIdeal 𝓞_ℂ_[p]).comap τ₀ := by
    refine ⟨⟨_, Ideal.comap_isPrime _ _, fun h => ?_⟩, rfl⟩
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hpP
    exact (Fact.out : p.Prime).ne_zero hpP
  have hw : GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen.IsOver p w := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.ConjugatePlaceEigen.IsOver
    rwa [hwP]
  obtain ⟨_, -⟩ := exists_toCompletion hw
  obtain ⟨e, he⟩ := exists_isPlaceIdem hw
  let π : ℤ_[p] ⊗[ℤ] 𝓞 E →ₐ[ℤ_[p]] Ow w := tauExt (p := p) (algebraMap (𝓞 E) (Ow w))
  have hπ : Function.Surjective π := toCompletion_surjective hw
  have hπe : π e = 1 := tauExt_eq_one hw he _ (mem_iff_algebraMap w)
  have hker : RingHom.ker π = Ideal.span {1 - e} := by
    ext x
    constructor
    · intro hx
      have h : e * x = 0 := mul_eq_zero_of_toCompletion hw he hx
      exact Ideal.mem_span_singleton'.2 ⟨x, by linear_combination -h⟩
    · intro hx
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [RingHom.mem_ker, map_mul, map_sub, map_one, hπe, sub_self, mul_zero]
  have hext : ∀ τ : 𝓞 E →+* 𝓞_ℂ_[p], (∀ a, ‖(τ a : ℂ_[p])‖ < 1 ↔ ‖(τ₀ a : ℂ_[p])‖ < 1) →
      ∃ t : Ow w →+* 𝓞_ℂ_[p], ∀ a, t (π (1 ⊗ₜ a)) = τ a := by
    intro τ hτ
    have h1 : tauExt (p := p) τ e = 1 := tauExt_eq_one hw he τ fun a => by
      rw [hwP, Ideal.mem_comap, mem_maximalIdeal_iff_norm_lt, mem_maximalIdeal_iff_norm_lt, hτ]
    have hk : RingHom.ker π.toRingHom ≤ RingHom.ker (tauExt (p := p) τ).toRingHom := by
      intro x hx
      have hx' : x ∈ Ideal.span {1 - e} := hker ▸ hx
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
      change tauExt (p := p) τ (a * (1 - e)) = 0
      rw [map_mul, map_sub, map_one, h1, sub_self, mul_zero]
    refine ⟨π.toRingHom.liftOfSurjective hπ ⟨(tauExt (p := p) τ).toRingHom, hk⟩, fun a => ?_⟩
    exact (RingHom.liftOfRightInverse_comp_apply π.toRingHom _ _
      ⟨(tauExt (p := p) τ).toRingHom, hk⟩ (1 ⊗ₜ a)).trans (tauExt_toPadic τ a)
  obtain ⟨t₀, ht₀⟩ := hext τ₀ fun _ => Iff.rfl
  exact ⟨Ow w, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.of_surjective π.toLinearMap hπ, faithfulSMul_Ow p, π, e, t₀, he.1, hπ, hker, ht₀,
    hext⟩
end GlobalTheory.PlaceRing
