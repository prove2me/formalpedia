-- Prove2me | solution 1 for GlobalTheory.T.hilbert90_finite_rightAction_charZero_field
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T15:13:03.07113+00:00
-- url     : https://prove2.me/submissions/0ce50b94-d633-4541-b9b8-bb1025a4acc7

import Mathlib
set_option autoImplicit false
theorem solution : ∀ (K : Type) [Field K] [CharZero K] (Γ : Type) [Group Γ] [Finite Γ] (σ : Γ → K →+* K),
    (∀ γ δ a, σ (γ * δ) a = σ δ (σ γ a)) → ∀ (c : Γ → Kˣ),
    (∀ γ δ, (c (γ * δ) : K) = σ δ (c γ) * c δ) → (∀ γ, (∀ a, σ γ a = a) → c γ = 1) →
    ∃ f : Kˣ, ∀ γ, σ γ f = c γ * f := by
  intro K _ _ Γ _ hfin σ hσ c hc hker
  have := Fintype.ofFinite Γ
  classical
  have h1 : ∀ a, σ 1 a = a := by
    intro a
    have h := hσ 1 1 a
    simp only [mul_one] at h
    exact ((σ 1).injective h).symm
  -- θ a
  let θ : K → K := fun a => ∑ δ, ((c δ)⁻¹ : Kˣ) * σ δ a
  have hθ : ∀ a γ, σ γ (θ a) = c γ * θ a := by
    intro a γ
    have term : ∀ δ, σ γ (((c δ)⁻¹ : Kˣ) * σ δ a : K) = (c γ : K) * ((((c (δ * γ))⁻¹ : Kˣ) : K) * σ (δ * γ) a) := by
      intro δ
      have e1 : σ γ (σ δ a) = σ (δ * γ) a := (hσ δ γ a).symm
      have e2 := hc δ γ
      rw [map_mul, e1]
      have hne : (σ γ (c δ : K)) ≠ 0 := by
        rw [map_ne_zero]; exact (c δ).ne_zero
      have : σ γ (((c δ)⁻¹ : Kˣ) : K) = (c γ : K) * ((c (δ * γ))⁻¹ : Kˣ) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_inv_eq_inv_val, e2]
        have := (c γ).ne_zero
        rw [e2] at *
        field_simp
      rw [this]; ring
    show σ γ (∑ δ, ((c δ)⁻¹ : Kˣ) * σ δ a) = c γ * ∑ δ, ((c δ)⁻¹ : Kˣ) * σ δ a
    rw [map_sum, Finset.sum_congr rfl (fun δ _ => term δ), ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight γ) (fun δ => (((c δ)⁻¹ : Kˣ) : K) * σ δ a)
  have hex : ∃ a, θ a ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hli := linearIndependent_monoidHom K K
    rw [linearIndependent_iff'] at hli
    let m : Γ → (K →* K) := fun δ => (σ δ).toMonoidHom
    let s : Finset (K →* K) := Finset.univ.image m
    have key := hli s (fun μ => ∑ δ ∈ Finset.univ.filter (fun δ => m δ = μ), (((c δ)⁻¹ : Kˣ) : K)) ?_ (m 1) ?_
    · have : ∑ δ ∈ Finset.univ.filter (fun δ => m δ = m 1), (((c δ)⁻¹ : Kˣ) : K)
          = ∑ δ ∈ Finset.univ.filter (fun δ => m δ = m 1), (1 : K) := by
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have hδ' : ∀ a, σ δ a = a := by
          intro a
          have := congrArg (fun f => f a) (Finset.mem_filter.mp hδ).2
          simp only [m, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at this
          rw [this, h1]
        rw [hker δ hδ']; simp
      rw [this] at key
      simp at key
      exact key rfl
    · funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_mul]
      have : ∀ x ∈ s, ∑ δ ∈ Finset.univ.filter (fun δ => m δ = x), (((c δ)⁻¹ : Kˣ) : K) * x a
          = ∑ δ ∈ Finset.univ.filter (fun δ => m δ = x), (((c δ)⁻¹ : Kˣ) : K) * σ δ a := by
        intro x _
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have := (Finset.mem_filter.mp hδ).2
        rw [← this]; rfl
      rw [Finset.sum_congr rfl this,
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := m)
          (fun δ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun δ => (((c δ)⁻¹ : Kˣ) : K) * σ δ a)]
      exact hcon a
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨a, ha⟩ := hex
  exact ⟨Units.mk0 (θ a) ha, fun γ => by
    exact hθ a γ⟩
