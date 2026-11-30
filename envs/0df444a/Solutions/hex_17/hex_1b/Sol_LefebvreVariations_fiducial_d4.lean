-- Prove2me | solution 1 for LefebvreVariations.fiducial_d4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:40:05.978128+00:00
-- url     : https://prove2.me/submissions/4a4af7b4-f816-4173-9dd8-881dc8c68533

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.InnerProductSpace.PiL2

open Complex

lemma sic4_w0 : ZMod.stdAddChar (0 : ZMod 4) = 1 := AddChar.map_zero_eq_one _

lemma sic4_w1 : ZMod.stdAddChar (1 : ZMod 4) = I := by
  have h := ZMod.stdAddChar_coe (N := 4) 1
  simp only [Int.cast_one, mul_one] at h
  rw [h, show 2 * (Real.pi : ℂ) * I / ((4:ℕ):ℂ) = (Real.pi / 2 : ℂ) * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

lemma sic4_w2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 from rfl, AddChar.map_add_eq_mul, sic4_w1, I_mul_I]

lemma sic4_w3 : ZMod.stdAddChar (3 : ZMod 4) = -I := by
  rw [show (3 : ZMod 4) = 1 + 2 from rfl, AddChar.map_add_eq_mul, sic4_w1, sic4_w2]; ring

lemma sic4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

lemma sic4_sum (f : ZMod 4 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sic4_sumR (f : ZMod 4 → ℝ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma sic4_arith :
    (1 : ZMod 4) + 1 = 2 ∧
    (1 : ZMod 4) + 2 = 3 ∧
    (1 : ZMod 4) + 3 = 0 ∧
    (2 : ZMod 4) + 1 = 3 ∧
    (2 : ZMod 4) + 2 = 0 ∧
    (2 : ZMod 4) + 3 = 1 ∧
    (3 : ZMod 4) + 1 = 0 ∧
    (3 : ZMod 4) + 2 = 1 ∧
    (3 : ZMod 4) + 3 = 2 ∧
    (2 : ZMod 4) * 2 = 0 ∧
    (2 : ZMod 4) * 3 = 2 ∧
    (3 : ZMod 4) * 2 = 2 ∧
    (3 : ZMod 4) * 3 = 1 := by decide

/-- Unnormalized fiducial: column of the SIC projector, with `s = √2`, `t = √(1 + √5)`. -/
noncomputable def sic4c (s t : ℝ) : ZMod 4 → ℂ :=
  ![⟨0, 4*s⟩, ⟨2*s - t^3 - 4, s*t^3 + 2*s - t^3⟩,
    ⟨8 - 4*s, 0⟩, ⟨2*s + t^3 - 4, -s*t^3 + 2*s + t^3⟩]

lemma sic4c0 (s t : ℝ) : sic4c s t 0 = ⟨0, 4*s⟩ := rfl
lemma sic4c1 (s t : ℝ) : sic4c s t 1 = ⟨2*s - t^3 - 4, s*t^3 + 2*s - t^3⟩ := rfl
lemma sic4c2 (s t : ℝ) : sic4c s t 2 = ⟨8 - 4*s, 0⟩ := rfl
lemma sic4c3 (s t : ℝ) : sic4c s t 3 = ⟨2*s + t^3 - 4, -s*t^3 + 2*s + t^3⟩ := rfl

lemma sic4_norm (s t : ℝ) (hs : s ^ 2 = 2) (ht : t ^ 4 = 2 * t ^ 2 + 4) :
    ∑ x, Complex.normSq (sic4c s t x) = -32*s*t^2 - 128*s + 64*t^2 + 256 := by
  rw [sic4_sumR, sic4c0, sic4c1, sic4c2, sic4c3]
  simp only [Complex.normSq_mk]
  linear_combination (2*t^6 + 48) * hs + (-4*s*t^2 - 8*s + 8*t^2 + 16) * ht

lemma sic4_overlap (s t : ℝ) (hs : s ^ 2 = 2) (ht : t ^ 4 = 2 * t ^ 2 + 4) (a b : ZMod 4)
    (hab : (a, b) ≠ (0, 0)) :
    Complex.normSq (∑ x : ZMod 4, star (sic4c s t x) *
      (ZMod.stdAddChar (b * x) * sic4c s t (x + a))) = (-32*s*t^2 - 128*s + 64*t^2 + 256) ^ 2 / 5 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := sic4_arith
  rw [sic4_sum]
  rcases sic4_cases a with rfl | rfl | rfl | rfl <;> rcases sic4_cases b with rfl | rfl | rfl | rfl
  · exact absurd rfl hab
  all_goals simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    sic4c0, sic4c1, sic4c2, sic4c3, sic4_w0, sic4_w1, sic4_w2, sic4_w3]
  all_goals simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]

  · linear_combination (64*s^2*t^6 - 256*s*t^6 + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 4096/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (4*s^2*t^12 - 64*s^2*t^6 + 256*s^2 - 16*s*t^12 + 256*s*t^6 - 1024*s + 40*t^12 - 640*t^6 - 1024*t^4/5 - 8192*t^2/5 - 3584/5) * hs + (-64*s*t^8 - 128*s*t^6 - 512*s*t^4 - 512*s*t^2 - 11264*s/5 + 96*t^8 + 192*t^6 + 768*t^4 + 768*t^2 + 16896/5) * ht

  · linear_combination (64*s^2*t^6 - 256*s*t^6 + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 4096/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (64*s^2*t^6 - 256*s*t^6 + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 4096/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (512*s^2 - 2048*s + 512*t^6 - 1024*t^4/5 - 8192*t^2/5 + 9216/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (64*s^2*t^6 + 1024*s^2 - 256*s*t^6 - 4096*s + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 14336/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (128*s^2*t^6 + 512*s^2 - 512*s*t^6 - 2048*s + 768*t^6 - 1024*t^4/5 - 8192*t^2/5 + 9216/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (4*s^2*t^12 - 64*s^2*t^6 + 256*s^2 - 16*s*t^12 + 256*s*t^6 - 1024*s + 40*t^12 - 640*t^6 - 1024*t^4/5 - 8192*t^2/5 - 3584/5) * hs + (-64*s*t^8 - 128*s*t^6 - 512*s*t^4 - 512*s*t^2 - 11264*s/5 + 96*t^8 + 192*t^6 + 768*t^4 + 768*t^2 + 16896/5) * ht

  · linear_combination (64*s^2*t^6 + 1024*s^2 - 256*s*t^6 - 4096*s + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 14336/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (4*s^2*t^12 - 64*s^2*t^6 + 256*s^2 - 16*s*t^12 + 256*s*t^6 - 1024*s + 40*t^12 - 640*t^6 - 1024*t^4/5 - 8192*t^2/5 - 3584/5) * hs + (-64*s*t^8 - 128*s*t^6 - 512*s*t^4 - 512*s*t^2 - 11264*s/5 + 96*t^8 + 192*t^6 + 768*t^4 + 768*t^2 + 16896/5) * ht

  · linear_combination (64*s^2*t^6 + 1024*s^2 - 256*s*t^6 - 4096*s + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 14336/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (64*s^2*t^6 - 256*s*t^6 + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 4096/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (128*s^2*t^6 + 512*s^2 - 512*s*t^6 - 2048*s + 768*t^6 - 1024*t^4/5 - 8192*t^2/5 + 9216/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (64*s^2*t^6 + 1024*s^2 - 256*s*t^6 - 4096*s + 640*t^6 - 1024*t^4/5 - 8192*t^2/5 + 14336/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

  · linear_combination (512*s^2 - 2048*s + 512*t^6 - 1024*t^4/5 - 8192*t^2/5 + 9216/5) * hs + (-1024*s*t^2 - 6144*s/5 + 1536*t^2 + 9216/5) * ht

lemma sic4_N_pos (s t : ℝ) (hs0 : s < 2) : 0 < -32*s*t^2 - 128*s + 64*t^2 + 256 := by
  have : -32*s*t^2 - 128*s + 64*t^2 + 256 = 32 * (4 + t ^ 2) * (2 - s) := by ring
  rw [this]; have := sq_nonneg t; apply mul_pos <;> [positivity; linarith]

theorem solution :
    ∃ ψ : ZMod 4 → ℂ,
      (∑ x : ZMod 4, Complex.normSq (ψ x)) = 1 ∧
      ∀ a b : ZMod 4, (a,b) ≠ (0,0) →
        Complex.normSq (∑ x : ZMod 4, star (ψ x) *
          (ZMod.stdAddChar (b*x) * ψ (x+a))) = (((4 : ℕ) : ℝ) + 1)⁻¹ := by
  set s : ℝ := √2
  set t : ℝ := √(1 + √5)
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht2 : t ^ 2 = 1 + √5 := Real.sq_sqrt (by positivity)
  have ht : t ^ 4 = 2 * t ^ 2 + 4 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; nlinarith
  have hs0 : s < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set N : ℝ := -32*s*t^2 - 128*s + 64*t^2 + 256 with hN
  have hNpos : 0 < N := sic4_N_pos s t hs0
  set r : ℝ := (√N)⁻¹
  have hr : r ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
  refine ⟨fun x => sic4c s t x * (r : ℂ), ?_, ?_⟩
  · simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← Finset.sum_mul, sic4_norm s t hs ht, ← hN, ← pow_two, hr, mul_inv_cancel₀ hNpos.ne']
  · intro a b hab
    have hsum : (∑ x : ZMod 4, star (sic4c s t x * (r : ℂ)) *
        (ZMod.stdAddChar (b * x) * (sic4c s t (x + a) * (r : ℂ)))) =
        (∑ x : ZMod 4, star (sic4c s t x) *
          (ZMod.stdAddChar (b * x) * sic4c s t (x + a))) * ((r ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hsum, Complex.normSq_mul, Complex.normSq_ofReal, sic4_overlap s t hs ht a b hab, ← hN, hr]
    field_simp
    norm_num
