-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_27_phase_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:41.286493+00:00
-- url     : https://prove2.me/submissions/02536244-4c1d-42a0-9b54-8daf5a2ea1f8

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (hN : 3 ≤ N) :
    (Odd N → ∀ s t : ℂ, s ^ N = 1 → t ^ N = 1 → s ^ 2 = t ^ 2 → s = t) ∧
    (∀ a b c : ℂ, (∀ s : ℂ, s ^ N = 1 → a - s * b - s ^ 2 * c = 0) → a = 0 ∧ b = 0 ∧ c = 0) ∧
    (Odd N → ∀ κ ρ s t : ℂ, s ^ N = 1 → t ^ N = 1 →
      1 - κ * s ^ 2 * ρ ^ 2 = 0 → 1 - κ * t ^ 2 * ρ ^ 2 = 0 → s = t) := by
  have sq_inj : Odd N → ∀ s t : ℂ, s ^ N = 1 → t ^ N = 1 → s ^ 2 = t ^ 2 → s = t := by
    rintro ⟨k, hk⟩ s t hs ht h2
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at ht; exact zero_ne_one ht
    set u := s / t with hu
    have hu2 : u ^ 2 = 1 := by rw [hu, div_pow, h2, div_self (pow_ne_zero 2 ht0)]
    have huN : u ^ N = 1 := by rw [hu, div_pow, hs, ht, div_one]
    have hu1 : u = 1 := by
      have : u ^ N = (u ^ 2) ^ k * u := by rw [hk, ← pow_mul, pow_succ]
      rw [this, hu2, one_pow, one_mul] at huN
      exact huN
    rw [hu, div_eq_one_iff_eq ht0] at hu1
    exact hu1
  refine ⟨sq_inj, ?_, ?_⟩
  · intro a b c h
    have hprim := Complex.isPrimitiveRoot_exp N (by omega)
    set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hr : ∀ i : ℕ, (ζ ^ i) ^ N = 1 := by
      intro i; rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    have h0 := h 1 (one_pow N)
    have h1 := h ζ (by simpa using hr 1)
    have h2 := h (ζ ^ 2) (hr 2)
    have d01 : (1 : ℂ) - ζ ≠ 0 := by
      intro e; have := hprim.pow_inj (i := 0) (j := 1) (by omega) (by omega)
      simp at this; exact this (by linear_combination e)
    have d02 : (1 : ℂ) - ζ ^ 2 ≠ 0 := by
      intro e; have := hprim.pow_inj (i := 0) (j := 2) (by omega) (by omega)
      simp at this; exact this (by linear_combination e)
    have d12 : ζ - ζ ^ 2 ≠ 0 := by
      intro e; have := hprim.pow_inj (i := 1) (j := 2) (by omega) (by omega)
      simp at this; exact this (by linear_combination e)
    -- b = -(1 + ζ) c and b = -(1 + ζ²) c
    have e1 : (1 - ζ) * (b + (1 + ζ) * c) = 0 := by linear_combination h1 - h0
    have e2 : (1 - ζ ^ 2) * (b + (1 + ζ ^ 2) * c) = 0 := by linear_combination h2 - h0
    have f1 := (mul_eq_zero.1 e1).resolve_left d01
    have f2 := (mul_eq_zero.1 e2).resolve_left d02
    have hc : c = 0 := by
      have : (ζ - ζ ^ 2) * c = 0 := by linear_combination f1 - f2
      exact (mul_eq_zero.1 this).resolve_left d12
    have hb : b = 0 := by rw [hc] at f1; linear_combination f1
    refine ⟨?_, hb, hc⟩
    rw [hb, hc] at h0; linear_combination h0
  · intro hodd κ ρ s t hs ht e1 e2
    apply sq_inj hodd s t hs ht
    have hk : κ * ρ ^ 2 ≠ 0 := by
      intro h0
      have : κ * s ^ 2 * ρ ^ 2 = 0 := by linear_combination s ^ 2 * h0
      rw [this] at e1; simp at e1
    have : (κ * ρ ^ 2) * (s ^ 2 - t ^ 2) = 0 := by linear_combination e2 - e1
    have := (mul_eq_zero.1 this).resolve_left hk
    linear_combination this
