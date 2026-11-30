-- Prove2me | solution 1 for IDPDilation.proposition_23_line_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:55:31.18628+00:00
-- url     : https://prove2.me/submissions/23bed2da-f750-45db-861f-deafa50d1a64

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

open FourBlockIP.FPT

theorem solution {m : ℕ} (h : (Fin m → ℤ) → EReal) (S : Set (Fin m → ℤ))
    (hS : ConvexExtensibleOnExt h S) (v : Fin m → ℤ) (i : ℕ) (hi : 1 ≤ i)
    (h0 : (0 : Fin m → ℤ) ∈ S) (hv : v ∈ S) (hiv : (i : ℤ) • v ∈ S) (a b : ℝ)
    (ha : h 0 = a) (hb : h ((i : ℤ) • v) = b) :
    h v ≤ ((((i : ℝ) - 1) / i * a + 1 / i * b : ℝ) : EReal) := by
  obtain ⟨F, hconv, hF⟩ := hS
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  set w1 : ℝ := ((i : ℝ) - 1) / i with hw1d
  set w2 : ℝ := 1 / (i : ℝ) with hw2d
  have p0 : ((castVec (0 : Fin m → ℤ)), a) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    show F _ ≤ _; rw [hF 0 h0, ha]
  have p1 : ((castVec ((i : ℤ) • v)), b) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    show F _ ≤ _; rw [hF _ hiv, hb]
  have hw1 : (0 : ℝ) ≤ w1 := by
    rw [hw1d]
    apply div_nonneg _ hi'.le
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hw2 : (0 : ℝ) ≤ w2 := by rw [hw2d]; positivity
  have hsum : w1 + w2 = 1 := by rw [hw1d, hw2d]; field_simp; ring
  have hc := hconv p0 p1 hw1 hw2 hsum
  have hpt : (w1 • castVec (0 : Fin m → ℤ) + w2 • castVec ((i : ℤ) • v)) = castVec v := by
    funext j
    simp only [castVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_natCast,
      Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, Pi.mul_apply, Pi.natCast_apply, Int.cast_mul]
    rw [hw2d]; field_simp
  have hval : (w1 • a + w2 • b) = w1 * a + w2 * b := by simp [smul_eq_mul]
  change F (w1 • (castVec (0 : Fin m → ℤ), a) + w2 • (castVec ((i : ℤ) • v), b)).1 ≤
    ((w1 • (castVec (0 : Fin m → ℤ), a) + w2 • (castVec ((i : ℤ) • v), b)).2 : EReal) at hc
  rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
    hpt, hval] at hc
  rw [← hF v hv]
  exact hc
