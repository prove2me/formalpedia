-- Prove2me | solution 1 for QuantumNoise.uncertainty_relation
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:04:15.248651+00:00
-- url     : https://prove2.me/submissions/7e6f5ccd-5ca5-4876-afac-5e7859634ff7

import Mathlib
import Definitions.hex_3b.hex_98.Def_QuantumNoise_IsState

open QuantumNoise

theorem solution {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]
    (ρ : 𝒜 →ₗ[ℂ] ℂ) (hρ : IsState ρ) (A B : 𝒜) (hA : star A = A) (hB : star B = B)
    (hA0 : ρ A = 0) (hB0 : ρ B = 0) :
    (1 / 4 : ℝ) * ‖ρ (A * B + B * A)‖ ^ 2 + (1 / 4 : ℝ) * ‖ρ (A * B - B * A)‖ ^ 2 ≤
      (ρ (A * A)).re * (ρ (B * B)).re := by
  -- expansion of ρ((A + z B)^*(A + z B))
  have key : ∀ z : ℂ, ρ (star (A + z • B) * (A + z • B)) =
      ρ (A * A) + z * ρ (A * B) + starRingEnd ℂ z * ρ (B * A) +
        (starRingEnd ℂ z * z) * ρ (B * B) := by
    intro z
    have : star (A + z • B) * (A + z • B) =
        A * A + z • (A * B) + (starRingEnd ℂ z) • (B * A) + (starRingEnd ℂ z * z) • (B * B) := by
      rw [star_add, star_smul, hA, hB]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      have : (star z : ℂ) = starRingEnd ℂ z := rfl
      rw [this, mul_comm z]; abel
    rw [this]; simp [map_add, map_smul, smul_eq_mul]
  set a := ρ (A * A)
  set b := ρ (B * B)
  set c := ρ (A * B)
  set d := ρ (B * A)
  have h1 := hρ.2 (A + (1:ℂ) • B)
  have h2 := hρ.2 (A + Complex.I • B)
  have h0 := hρ.2 (A + (0:ℂ) • B)
  have hb := hρ.2 B
  rw [key] at h1 h2 h0
  rw [hB] at hb
  simp at h0 h1 h2
  -- h0 : a.im = 0 ∧ 0 ≤ a.re
  obtain ⟨ha_im, ha_re⟩ := h0
  obtain ⟨hb_im, hb_re⟩ := hb
  have hd : d = starRingEnd ℂ c := by
    apply Complex.ext <;> simp <;> linarith [h1.1, h2.1, ha_im, hb_im]
  have hq : ∀ t : ℝ, 0 ≤ ((c.re ^ 2 + c.im ^ 2) * b.re) * (t * t) +
      (-2 * (c.re ^ 2 + c.im ^ 2)) * t + a.re := by
    intro t
    have := (hρ.2 (A + (-(t : ℂ) * starRingEnd ℂ c) • B)).2
    rw [key, hd] at this
    simp [Complex.mul_re, Complex.mul_im] at this
    nlinarith [this, hb_im]
  have hdis := discrim_le_zero hq
  unfold discrim at hdis
  have hn : 0 ≤ c.re ^ 2 + c.im ^ 2 := by positivity
  have hmain : c.re ^ 2 + c.im ^ 2 ≤ a.re * b.re := by
    rcases hn.lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; positivity
  have e1 : ‖c + d‖ ^ 2 = 4 * c.re ^ 2 := by
    rw [hd, Complex.add_conj, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e2 : ‖c - d‖ ^ 2 = 4 * c.im ^ 2 := by
    rw [hd, Complex.sub_conj, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [map_add, map_sub]
  rw [e1, e2]; nlinarith
