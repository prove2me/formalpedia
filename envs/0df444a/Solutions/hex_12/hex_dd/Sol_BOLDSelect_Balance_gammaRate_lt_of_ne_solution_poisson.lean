-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_lt_of_ne_solution_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:29:12.605824+00:00
-- url     : https://prove2.me/submissions/b8ae07f4-5aaa-4b0c-a917-54e5a351cfec

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bu_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ root Fam N θ x y) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by
  have hv0 : 0 < v := by
    rcases le_total (θ x) (θ y) with h | h
    · rw [uIcc_of_le h] at hv; linarith [hv.1]
    · rw [uIcc_of_ge h] at hv; linarith [hv.1]
  set A : ℝ := (N x : ℝ) with hA
  set B : ℝ := (N y : ℝ) with hB
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hAB : 0 < A + B := by rw [hA, hB]; exact_mod_cast hN
  set L : ℝ := (A * Real.log (θ x) + B * Real.log (θ y)) / (A + B) with hL
  set U : ℝ := Real.exp L with hU
  obtain ⟨hr, hg⟩ := gammaRate_poisson Fam hFam N θ x y hθx hθy hN U rfl
  rw [hr] at hvu
  have hU0 : 0 < U := Real.exp_pos _
  have hlogU : Real.log U = L := by rw [hU, Real.log_exp]
  have key : (A + B) * L = A * Real.log (θ x) + B * Real.log (θ y) := by
    rw [hL]; field_simp
  have hψ : 0 < v * Real.log (v / U) - v + U := bu_psi_pos v U hv0 hU0 hvu
  rw [Real.log_div hv0.ne' hU0.ne', hlogU] at hψ
  have r1 := bu_rate Fam hFam x v (θ x) hθx hv0
  have r2 := bu_rate Fam hFam y v (θ y) hθy hv0
  have p1 := bu_psi_nonneg v (θ x) hv0 hθx
  rw [hg, r1, r2]
  have c1 : (N x : ℝ≥0∞) = ENNReal.ofReal A := by rw [hA, ENNReal.ofReal_natCast]
  have c2 : (N y : ℝ≥0∞) = ENNReal.ofReal B := by rw [hB, ENNReal.ofReal_natCast]
  rw [c1, c2, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hB0,
    ← ENNReal.ofReal_add (mul_nonneg hA0 p1) (mul_nonneg hB0 (bu_psi_nonneg v (θ y) hv0 hθy))]
  have hpos : 0 < A * (v * Real.log (v / θ x) - v + θ x) + B * (v * Real.log (v / θ y) - v + θ y) := by
    rw [Real.log_div hv0.ne' hθx.ne', Real.log_div hv0.ne' hθy.ne']
    have e : A * (v * (Real.log v - Real.log (θ x)) - v + θ x) +
        B * (v * (Real.log v - Real.log (θ y)) - v + θ y) =
        (A + B) * (v * (Real.log v - L) - v + U) + (A * θ x + B * θ y - (A + B) * U) := by
      linear_combination v * key
    have hΓ : 0 ≤ A * θ x + B * θ y - (A + B) * U := by
      have q1 := bu_psi_nonneg U (θ x) hU0 hθx
      have q2 := bu_psi_nonneg U (θ y) hU0 hθy
      rw [Real.log_div hU0.ne' hθx.ne', hlogU] at q1
      rw [Real.log_div hU0.ne' hθy.ne', hlogU] at q2
      have e2 : A * (U * (L - Real.log (θ x)) - U + θ x) + B * (U * (L - Real.log (θ y)) - U + θ y) =
          A * θ x + B * θ y - (A + B) * U := by
        linear_combination U * key
      nlinarith [mul_nonneg hA0 q1, mul_nonneg hB0 q2]
    rw [e]; nlinarith [mul_pos hAB hψ]
  rw [ENNReal.ofReal_lt_ofReal_iff hpos]
  rw [Real.log_div hv0.ne' hθx.ne', Real.log_div hv0.ne' hθy.ne']
  have e : A * (v * (Real.log v - Real.log (θ x)) - v + θ x) +
      B * (v * (Real.log v - Real.log (θ y)) - v + θ y) -
      (A * θ x + B * θ y - (A + B) * U) = (A + B) * (v * (Real.log v - L) - v + U) := by
    linear_combination v * key
  nlinarith [mul_pos hAB hψ]


