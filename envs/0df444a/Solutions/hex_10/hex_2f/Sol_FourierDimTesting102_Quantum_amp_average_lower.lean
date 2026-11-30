-- Prove2me | solution 1 for FourierDimTesting102.Quantum.amp_average_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:46.997304+00:00
-- url     : https://prove2.me/submissions/7c81f6e8-de32-473b-82a2-c9dc9041eee7

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace FourierDimTesting102.Quantum.AvgAux

theorem sum_cos_mul (φ : ℝ) (M : ℕ) :
    2 * Real.sin φ * ∑ j ∈ Finset.range M, Real.cos ((2 * (j : ℝ) + 1) * φ) =
      Real.sin (2 * (M : ℝ) * φ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 2 * ((M + 1 : ℕ) : ℝ) * φ = (2 * (M : ℝ) + 1) * φ + φ := by push_cast; ring
    have h2 : 2 * (M : ℝ) * φ = (2 * (M : ℝ) + 1) * φ - φ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

theorem sum_sin_sq (θ : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      (M : ℝ) / 2 - (∑ j ∈ Finset.range M, Real.cos ((2 * (j : ℝ) + 1) * (2 * θ))) / 2 := by
  calc ∑ j ∈ Finset.range M, Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2
      = ∑ j ∈ Finset.range M, (1 / 2 - Real.cos ((2 * (j : ℝ) + 1) * (2 * θ)) / 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.sin_sq_eq_half_sub]
        congr 3
        ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        ring

theorem main (p ε : ℝ) (L : ℕ) (hε : 0 < ε) (hp : 2 * ε ≤ p) (hp1 : p ≤ 1)
    (hL : 2 / Real.sqrt ε ≤ L) :
    1 / 8 ≤ p / 2 + (1 / (2 * ((L : ℝ) + 1))) *
      ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt p)) ^ 2 := by
  set θ := Real.arcsin (Real.sqrt p) with hθ
  set S := ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 with hS
  have hM : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hp4 : 1 / 4 ≤ p
  · have : 0 ≤ (1 / (2 * ((L : ℝ) + 1))) * S := by positivity
    linarith
  push Not at hp4
  have hp0 : 0 ≤ p := by linarith
  have hsq : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have hsin : Real.sin θ = Real.sqrt p :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hsq
  have hcos : Real.cos θ = Real.sqrt (1 - Real.sqrt p ^ 2) := Real.cos_arcsin _
  rw [Real.sq_sqrt hp0] at hcos
  have hc2 : 1 / 2 ≤ Real.sqrt (1 - p) := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sin (2 * θ) = 2 * Real.sqrt p * Real.sqrt (1 - p) := by
    rw [Real.sin_two_mul, hsin, hcos]
  have hse : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqe : Real.sqrt ε ≤ Real.sqrt p := Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < Real.sqrt p := lt_of_lt_of_le hse hsqe
  have hs2pos : 0 < Real.sin (2 * θ) := by rw [hs2]; positivity
  have hMs : 1 ≤ ((L : ℝ) + 1) * Real.sin (2 * θ) := by
    have h1 : 2 ≤ (L : ℝ) * Real.sqrt ε := by
      rw [div_le_iff₀ hse] at hL; linarith
    have h3 : Real.sqrt p ≤ 2 * Real.sqrt p * Real.sqrt (1 - p) := by nlinarith
    rw [hs2]
    calc (1 : ℝ) ≤ (L : ℝ) * Real.sqrt ε := by linarith
      _ ≤ (L : ℝ) * Real.sqrt p := by gcongr
      _ ≤ ((L : ℝ) + 1) * Real.sqrt p := by nlinarith
      _ ≤ ((L : ℝ) + 1) * (2 * Real.sqrt p * Real.sqrt (1 - p)) := by gcongr
  set C := ∑ j ∈ Finset.range (L + 1), Real.cos ((2 * (j : ℝ) + 1) * (2 * θ)) with hC
  have hCid := sum_cos_mul (2 * θ) (L + 1)
  rw [← hC] at hCid
  have hle : 2 * Real.sin (2 * θ) * C ≤ 1 := by rw [hCid]; exact Real.sin_le_one _
  have hCle : 2 * C ≤ (L : ℝ) + 1 := by
    by_contra h
    push Not at h
    have : Real.sin (2 * θ) * ((L : ℝ) + 1) < Real.sin (2 * θ) * (2 * C) :=
      mul_lt_mul_of_pos_left h hs2pos
    nlinarith
  have hSid : S = (((L + 1 : ℕ) : ℝ)) / 2 - C / 2 := sum_sin_sq θ (L + 1)
  push_cast at hSid
  have hS4 : ((L : ℝ) + 1) / 4 ≤ S := by rw [hSid]; linarith
  have : 1 / 8 ≤ (1 / (2 * ((L : ℝ) + 1))) * S := by
    rw [show (1 / (2 * ((L : ℝ) + 1))) * S = S / (2 * ((L : ℝ) + 1)) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  linarith

end FourierDimTesting102.Quantum.AvgAux

theorem solution (p ε : ℝ) (L : ℕ) (hε : 0 < ε) (hp : 2 * ε ≤ p) (hp1 : p ≤ 1)
    (hL : 2 / Real.sqrt ε ≤ L) :
    1 / 8 ≤ p / 2 + (1 / (2 * ((L : ℝ) + 1))) *
      ∑ j ∈ Finset.range (L + 1), Real.sin ((2 * (j : ℝ) + 1) * Real.arcsin (Real.sqrt p)) ^ 2 :=
  FourierDimTesting102.Quantum.AvgAux.main p ε L hε hp hp1 hL
