-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.ideal_ne_zero_and_count_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:04:18.438165+00:00
-- url     : https://prove2.me/submissions/77889bd8-6ee2-45ea-b81a-eb60a13014c6

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_27.hex_a6.Thm_GlobalTheory_AdelicU_primesOver_eq_split
import Theorems.hex_b9.hex_2f.Thm_GlobalTheory_AdelicU_valued_apply_eq_valuation
import Theorems.hex_86.hex_5b.Thm_GlobalTheory_PlaneSkewIdeal_col_spec
import Theorems.hex_22.hex_94.Thm_GlobalTheory_PlaneSkewIdeal_count_eq_zero
import Theorems.hex_3f.hex_79.Thm_GlobalTheory_PlaneSkewIdeal_exists_den
import Theorems.hex_2c.hex_f8.Thm_GlobalTheory_PlaneSkewIdeal_formL_apply
import Theorems.hex_e2.hex_0b.Thm_GlobalTheory_PlaneSkewIdeal_form_skew
import Theorems.hex_29.hex_66.Thm_GlobalTheory_PlaneSkewIdeal_valuation_le_one_of_trace
import Theorems.hex_b7.hex_47.Thm_GlobalTheory_T_different_coprime_at_good_places
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)}
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) {n n₁ : ℕ} (H : Plane E n n₁) (Y : Spc F E n) (Y₁ : Spc F E n₁) (i₀ i₁ r s : ℕ), B.IsGood σ → Y.IsSkew σ B r s → H.IsAdapted σ B Y Y₁ i₀ i₁ → i₀ < i₁ → i₁ < n → H.𝔟 ≠ 0 ∧ ∀ v ∈ B.P, ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → FractionalIdeal.count E w H.𝔟 = 0 := by
  intro F E _ _ _ _ _ σ B n n₁ H Y Y₁ i₀ i₁ r s hB hY hH h01 h1n
  have hσ := cm_conj_conj hB.cm
  have hsk := form_skew hσ hY.skew
  have hyx : form σ Y.J H.y H.x = -1 := by rw [hsk, hH.xy, map_one]
  have hzy : ∀ z ∈ Y.L, form σ Y.J z H.y • H.x ∈ Y.L := fun z hz => by
    obtain ⟨a, t, u, ha, -, -, rfl⟩ := hH.split z hz
    have : formL σ Y.J H.y (a • H.x + H.ι *ᵥ u + t • H.y) = a := by
      rw [map_add, map_add, map_smul, map_smul]
      simp [formL_apply, hH.xy, hH.yy, (hH.orth u).2]
    rwa [show form σ Y.J _ H.y = a from this]
  have hzx : ∀ z ∈ Y.L, form σ Y.J z H.x • H.y ∈ Y.L := fun z hz => by
    obtain ⟨a, t, u, -, ht, -, rfl⟩ := hH.split z hz
    have : formL σ Y.J H.x (a • H.x + H.ι *ᵥ u + t • H.y) = -t := by
      rw [map_add, map_add, map_smul, map_smul]
      simp [formL_apply, hH.xx, hyx, (hH.orth u).1]
    rw [show form σ Y.J _ H.x = -t from this, neg_smul]
    exact neg_mem ht
  refine ⟨fun h0 => ?_, fun v hv w hw => ?_⟩
  · have h1 : Submodule.span E (Y.L : Set (Fin n → E)) ≤ LinearMap.ker (formL σ Y.J H.y) := by
      rw [Submodule.span_le]
      intro z hz
      have := (hH.ideal _).2 (hzy z hz)
      rw [h0] at this
      simpa [formL_apply] using this
    haveI := hY.lat
    rw [Submodule.IsLattice.span_eq_top] at h1
    have := h1 (Submodule.mem_top (x := H.x))
    simp [formL_apply, hH.xy] at this
  set τ := B.τ ⟨v, hv⟩ with hτ
  obtain ⟨hx1, hx2⟩ := col_spec (hY.bas ⟨v, hv⟩) ((hH.bas ⟨v, hv⟩ ⟨i₀, h01.trans h1n⟩).1 rfl)
  obtain ⟨hy1, hy2⟩ := col_spec (hY.bas ⟨v, hv⟩) ((hH.bas ⟨v, hv⟩ ⟨i₁, h1n⟩).2.1 rfl)
  have hm : w.asIdeal ∈ v.asIdeal.primesOver (𝓞 E) := ⟨w.isPrime, ⟨hw ▸ rfl⟩⟩
  rw [primesOver_eq_split hB.cm τ] at hm
  rcases hm with e | e
  · obtain rfl : w = splitPrime τ := HeightOneSpectrum.ext e
    obtain ⟨z, hz, hz1⟩ := hx2 (Y.J *ᵥ fun i => σ (H.y i)) (by
      change Valued.v (τ (form σ Y.J H.x H.y)) = 1
      rw [hH.xy]; simp)
    refine count_eq_zero _ (fun a ha => ?_) ((hH.ideal _).2 (hzy z hz)) ?_
    · rw [← valued_apply_eq_valuation]; exact hx1 a ((hH.ideal a).1 ha)
    · rw [← valued_apply_eq_valuation]; exact le_antisymm (hx1 _ (hzy z hz)) hz1
  · obtain rfl : w = splitPrime (τ.comp σ) := HeightOneSpectrum.ext e
    have hD := GlobalTheory.T.different_coprime_at_good_places σ B hB v hv _ hw
    obtain ⟨z, hz, hz1⟩ := hy2 (Y.J *ᵥ fun i => σ (H.x i)) (by
      change Valued.v (τ (form σ Y.J H.y H.x)) = 1
      rw [hyx]; simp)
    have hz2 : Valued.v (τ (form σ Y.J z H.x)) = 1 := le_antisymm (hy1 _ (hzx z hz)) hz1
    haveI := hY.lat
    obtain ⟨d, hd, hdL⟩ := exists_den (splitPrime τ)
      (N := Y.L.map ((formL σ Y.J H.x).restrictScalars (𝓞 E))) (Submodule.IsLattice.fg.map _) (by
        rintro _ ⟨z', hz', rfl⟩
        rw [← valued_apply_eq_valuation]
        exact hy1 _ (hzx z' hz'))
    have hsm : ∀ (a : E) z', form σ Y.J (a • H.x) z' = -(a * σ (form σ Y.J z' H.x)) := fun a z' => by
      have := (formL σ Y.J z').map_smul a H.x
      rw [show form σ Y.J (a • H.x) z' = a * form σ Y.J H.x z' from this, hsk H.x, mul_neg]
    refine count_eq_zero _ (u := σ d) (fun a ha => ?_) ((hH.ideal _).2 ((hY.dual _).2 fun z' hz' o => ?_)) ?_
    · have h1 := valuation_le_one_of_trace _ hD ((hY.dual _).1 ((hH.ideal a).1 ha) z hz)
      rw [hsm, Valuation.map_neg, map_mul, ← valued_apply_eq_valuation _ (σ _), AlgHom.comp_apply, hσ, hz2,
        mul_one] at h1
      exact h1
    · obtain ⟨m, hm⟩ := hdL _ ⟨z', hz', rfl⟩
      have hm' : (d : E) * form σ Y.J z' H.x = m := hm
      rw [hsm, ← map_mul, hm']
      exact Algebra.isIntegral_trace (o * -conjO σ m : 𝓞 E).2
    · rw [← valued_apply_eq_valuation, AlgHom.comp_apply, hσ, valued_apply_eq_valuation]
      exact ((splitPrime τ).valuation_eq_one_iff_notMem (K := E)).2 hd
