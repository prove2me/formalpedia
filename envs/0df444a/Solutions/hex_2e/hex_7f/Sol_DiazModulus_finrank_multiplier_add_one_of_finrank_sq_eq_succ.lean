-- Prove2me | solution 1 for DiazModulus.finrank_multiplier_add_one_of_finrank_sq_eq_succ
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:35:15.409471+00:00
-- url     : https://prove2.me/submissions/74c96d5c-c34b-4f1b-9d21-2c785458d65a

import Mathlib

open Polynomial

namespace DiazModulus

/-- A linear functional vanishing on `S` and equal to `1` at `e ∉ S`. -/
theorem finrank_multiplier_add_one_of_finrank_sq_eq_succ_aux_dual {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A]
    (S : Submodule k A) (e : A) (he : e ∉ S) :
    ∃ φ : A →ₗ[k] k, φ e = 1 ∧ ∀ s ∈ S, φ s = 0 := by
  have hq : S.mkQ e ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (A ⧸ S), f (S.mkQ e) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff k _).mp h)
  refine ⟨(f (S.mkQ e))⁻¹ • (f ∘ₗ S.mkQ), ?_, ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  · intro s hs
    simp [(Submodule.Quotient.mk_eq_zero S).mpr hs]

/-- Lemma K, core (rank-one `b`): if `1 ∈ S`, `dim S² = dim S + 1`, `S³ ≠ S²`, then the multiplier
space `{x ∈ S : xS ⊆ S}` is a hyperplane of `S`. -/
theorem finrank_multiplier_add_one_of_finrank_sq_eq_succ {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (S : Submodule k A) (h1 : (1 : A) ∈ S)
    (h2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1) (h3 : S * S * S ≠ S * S)
    (M : Submodule k A) (hM : ∀ x : A, x ∈ M ↔ x ∈ S ∧ ∀ t ∈ S, x * t ∈ S) :
    Module.finrank k M + 1 = Module.finrank k S := by
  -- `S ≤ S²` and `S² ≤ S³`
  have hle : ∀ T : Submodule k A, T ≤ T * S := fun T x hx => by
    simpa using Submodule.mul_mem_mul hx h1
  have hSS : S ≤ S * S := hle S
  have hSSS : S * S ≤ S * S * S := hle (S * S)
  -- `e ∈ S² ∖ S`
  have hne : S ≠ S * S := by
    intro h
    rw [← h] at h2
    omega
  obtain ⟨e, heSS, heS⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hSS hne)
  obtain ⟨φ, hφe, hφS⟩ := finrank_multiplier_add_one_of_finrank_sq_eq_succ_aux_dual S e heS
  -- `S² = S ⊔ k e`
  have hsup : S ⊔ k ∙ e = S * S := by
    have hle' : S ⊔ k ∙ e ≤ S * S := sup_le hSS ((Submodule.span_singleton_le_iff_mem _ _).mpr heSS)
    have hlt : S < S ⊔ k ∙ e :=
      lt_of_le_of_ne le_sup_left (fun h => heS (h ▸ Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self e)))
    have a1 := Submodule.finrank_lt_finrank_of_lt hlt
    have a2 := Submodule.finrank_mono hle'
    exact Submodule.eq_of_le_of_finrank_eq hle' (by omega)
  -- decomposition: `u ∈ S² → u - φ u • e ∈ S`
  have hdec : ∀ u ∈ S * S, u - φ u • e ∈ S := by
    intro u hu
    rw [← hsup] at hu
    obtain ⟨s, hs, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simpa [hφS s hs, hφe] using hs
  -- the associativity identity
  have hid : ∀ y ∈ S, ∀ y' ∈ S, ∀ y'' ∈ S,
      φ (y * y') • (y'' * e) - φ (y' * y'') • (y * e) ∈ S * S := by
    intro y hy y' hy' y'' hy''
    have hs := hdec _ (Submodule.mul_mem_mul hy hy')
    have hs' := hdec _ (Submodule.mul_mem_mul hy' hy'')
    have key : φ (y * y') • (y'' * e) - φ (y' * y'') • (y * e)
        = (y' * y'' - φ (y' * y'') • e) * y - (y * y' - φ (y * y') • e) * y'' := by
      simp only [Algebra.smul_def]; ring
    rw [key]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul hs' hy) (Submodule.mul_mem_mul hs hy'')
  -- `y₀ ∈ S` with `y₀ e ∉ S²`
  obtain ⟨y₀, hy₀, hy₀e⟩ : ∃ y₀ ∈ S, y₀ * e ∉ S * S := by
    by_contra h
    push_neg at h
    apply h3
    refine le_antisymm ?_ hSSS
    refine Submodule.mul_le.mpr fun u hu y hy => ?_
    have : u * y = (u - φ u • e) * y + φ u • (y * e) := by
      simp only [Algebra.smul_def]; ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (hdec u hu) hy)
      (Submodule.smul_mem _ _ (h y hy))
  -- elements killing the relevant part of `b` are multipliers
  have hmulS : ∀ y ∈ S, (∀ t ∈ S, φ (t * y₀) • (y * e) ∈ S * S) → ∀ t ∈ S, y * t ∈ S := by
    intro y hy hyt t ht
    have h4 := Submodule.add_mem _ (hid y hy t ht y₀ hy₀) (hyt t ht)
    rw [sub_add_cancel] at h4
    have h5 : φ (y * t) = 0 := by
      by_contra hc
      exact hy₀e ((Submodule.smul_mem_iff _ hc).mp h4)
    simpa [h5] using hdec _ (Submodule.mul_mem_mul hy ht)
  -- `M ≠ S`
  have hMS : M ≤ S := fun x hx => ((hM x).mp hx).1
  have hMlt : M < S := by
    refine lt_of_le_of_ne hMS fun h => heS ?_
    have : S * S ≤ S := Submodule.mul_le.mpr fun x hx t ht =>
      ((hM x).mp (h ▸ hx)).2 t ht
    exact this heSS
  -- `y₁ ∈ S` with `b(y₀, y₁) ≠ 0`
  obtain ⟨y₁, hy₁, hb⟩ : ∃ y₁ ∈ S, φ (y₀ * y₁) ≠ 0 := by
    by_contra h
    push_neg at h
    apply heS
    have : S * S ≤ S := Submodule.mul_le.mpr fun y hy t ht =>
      hmulS y hy (fun t ht => by simp [mul_comm t y₀, h t ht]) t ht
    exact this heSS
  -- the hyperplane `ker b(y₀, ·)` lies in `M`
  have hker : ∀ y ∈ S, φ (y₀ * y) = 0 → y ∈ M := by
    intro y hy hy0
    have h6 := hid y₁ hy₁ y₀ hy₀ y hy
    rw [hy0, zero_smul, sub_zero] at h6
    have hc : φ (y₁ * y₀) ≠ 0 := by rwa [mul_comm]
    have hye : y * e ∈ S * S := (Submodule.smul_mem_iff _ hc).mp h6
    exact (hM y).mpr ⟨hy, hmulS y hy fun t _ => Submodule.smul_mem _ _ hye⟩
  have hSle : S ≤ M ⊔ k ∙ y₁ := by
    intro y hy
    set c := φ (y₀ * y) / φ (y₀ * y₁)
    have hm : y - c • y₁ ∈ M := by
      refine hker _ (Submodule.sub_mem _ hy (Submodule.smul_mem _ _ hy₁)) ?_
      rw [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb, sub_self]
    have : y = (y - c • y₁) + c • y₁ := by abel
    rw [this]
    exact Submodule.add_mem_sup hm (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y₁))
  have b1 := Submodule.finrank_lt_finrank_of_lt hMlt
  have b2 := Submodule.finrank_mono hSle
  have b3 := Submodule.finrank_add_le_finrank_add_finrank M (k ∙ y₁)
  have hy1ne : y₁ ≠ 0 := by rintro rfl; simp at hb
  have b4 : Module.finrank k (k ∙ y₁) ≤ 1 := (finrank_span_singleton hy1ne).le
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (S : Submodule k A) (h1 : (1 : A) ∈ S)
    (h2 : Module.finrank k ↥(S * S) = Module.finrank k S + 1) (h3 : S * S * S ≠ S * S)
    (M : Submodule k A) (hM : ∀ x : A, x ∈ M ↔ x ∈ S ∧ ∀ t ∈ S, x * t ∈ S) :
    Module.finrank k M + 1 = Module.finrank k S :=
  DiazModulus.finrank_multiplier_add_one_of_finrank_sq_eq_succ S h1 h2 h3 M hM
