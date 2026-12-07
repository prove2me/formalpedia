-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P47.balanced_input_bias_and_yield
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:18:27.500374+00:00
-- url     : https://prove2.me/submissions/9418341f-8bbf-4f1c-84ca-2f41a1266d73

import Definitions.hex_01.hex_d8.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

open QAlgorithms.Papers.Independent.Intakethird100.P47

theorem solution (p : Behavior) (hp : IsBehavior p)
    (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r ∧ r ≤ 1)
    (h00 : p false false false false = x) (h11 : p true true false false = y)
    (h10 : p true false false false = 0) (h01 : p false true false false = 0) :
    let w := binarySettingLaw r r
    let rb := Real.sqrt y / (Real.sqrt x + Real.sqrt y)
    0 < siftingProbability p w ∧ 0 < rb ∧ rb < 1 ∧
    ((∀ A, aliceMarginal (acceptedLaw p w) A = 1 / 2) ↔ x * r ^ 2 = y * (1 - r) ^ 2) ∧
    (x * r ^ 2 = y * (1 - r) ^ 2 ↔ r = rb) ∧
    (r = rb → siftingProbability p w = 2 * x * r ^ 2 ∧
      siftingProbability p w = 2 * x * y / (Real.sqrt x + Real.sqrt y) ^ 2) ∧
    (x = (5 * Real.sqrt 5 - 11) / 2 → y = Real.sqrt 5 - 2 →
      rb = (Real.sqrt 5 - 1) / 2) := by
  intro w rb
  obtain ⟨hr0, hr1⟩ := hr
  have hS : siftingProbability p w = x * r ^ 2 + y * (1 - r) ^ 2 := by
    simp only [siftingProbability, acceptedMass, w, binarySettingLaw, Fintype.sum_bool,
      if_true, Bool.false_eq_true, if_false, h00, h11, h10, h01]
    ring
  have hM0 : aliceMarginal (acceptedLaw p w) false = x * r ^ 2 / siftingProbability p w := by
    simp only [aliceMarginal, acceptedLaw, acceptedMass, w, binarySettingLaw, Fintype.sum_bool,
      if_true, Bool.false_eq_true, if_false, h00, h01]
    ring
  have hM1 : aliceMarginal (acceptedLaw p w) true = y * (1 - r) ^ 2 / siftingProbability p w := by
    simp only [aliceMarginal, acceptedLaw, acceptedMass, w, binarySettingLaw, Fintype.sum_bool,
      if_true, Bool.false_eq_true, if_false, h11, h10]
    ring
  have hSpos : 0 < siftingProbability p w := by
    rw [hS]
    rcases eq_or_lt_of_le hr0 with h | h
    · subst h; nlinarith
    · nlinarith [mul_pos hx (pow_pos h 2), mul_nonneg hy.le (sq_nonneg (1 - r))]
  have sx := Real.sqrt_pos.2 hx
  have sy := Real.sqrt_pos.2 hy
  have hsx := Real.sq_sqrt hx.le
  have hsy := Real.sq_sqrt hy.le
  have hden : 0 < Real.sqrt x + Real.sqrt y := by linarith
  have hkey : x * r ^ 2 = y * (1 - r) ^ 2 ↔ r = rb := by
    have e1 : x * r ^ 2 = (Real.sqrt x * r) ^ 2 := by rw [mul_pow, hsx]
    have e2 : y * (1 - r) ^ 2 = (Real.sqrt y * (1 - r)) ^ 2 := by rw [mul_pow, hsy]
    rw [e1, e2, sq_eq_sq₀ (by positivity) (mul_nonneg sy.le (by linarith))]
    simp only [rb]
    rw [eq_div_iff hden.ne']
    constructor <;> intro h <;> linarith
  refine ⟨hSpos, div_pos sy hden, (div_lt_one hden).2 (by linarith), ?_, hkey, ?_, ?_⟩
  · constructor
    · intro h
      have a := h false
      have b := h true
      rw [hM0] at a
      rw [hM1] at b
      have := a.trans b.symm
      rwa [div_left_inj' hSpos.ne'] at this
    · intro h A
      cases A
      · rw [hM0, div_eq_iff hSpos.ne', hS, h]; ring
      · rw [hM1, div_eq_iff hSpos.ne', hS, h]; ring
  · intro h
    have he := hkey.2 h
    refine ⟨by rw [hS, ← he]; ring, ?_⟩
    rw [hS, h]
    simp only [rb]
    have h1r : 1 - Real.sqrt y / (Real.sqrt x + Real.sqrt y) =
        Real.sqrt x / (Real.sqrt x + Real.sqrt y) := by
      field_simp; ring
    rw [h1r, div_pow, div_pow, hsx, hsy]
    field_simp
    ring
  · intro hxv hyv
    have s5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have s5p : (2:ℝ) < Real.sqrt 5 := by
      rw [show (2:ℝ) = Real.sqrt 4 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    set g := (Real.sqrt 5 - 1) / 2 with hg
    have gpos : 0 < g := by rw [hg]; linarith
    have hxy : x = g ^ 2 * y := by rw [hxv, hyv, hg]; ring_nf; rw [s5]; nlinarith [s5]
    have hsxg : Real.sqrt x = g * Real.sqrt y := by
      rw [hxy, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq gpos.le]
    simp only [rb]
    rw [hsxg, div_eq_iff (by positivity)]
    have : g * g + g = 1 := by rw [hg]; ring_nf; rw [s5]; ring
    nlinarith [this]
