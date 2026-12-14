-- Prove2me | solution 1 for QDriftCompiler.eq_E6_E8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:03.879523+00:00
-- url     : https://prove2.me/submissions/ecfd75cc-f2f2-4a6a-ad94-7d4c0ee00e45

import Mathlib
import Definitions.hex_c1.hex_df.Def_QDriftCompiler_PhaseCosts

noncomputable section

open QDriftCompiler

namespace QDriftE6E8Sol

/-- The geometric sum `Σ_{j=1}^m 2^j = 2 (2^m - 1)`, indexed by `j : Fin m` with exponent
`j.val + 1`. -/
theorem sum_two_pow (m : ℕ) :
    ∑ j : Fin m, (2 : ℝ) ^ (j.val + 1) = 2 * ((2 : ℝ) ^ m - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ (i + 1)) m]
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `2^m - 1 > 0` for `m ≥ 1`. -/
theorem two_pow_sub_one_pos (m : ℕ) (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  linarith

/-- (E7): the cost of round `j` at the optimal split. -/
theorem round_cost (m : ℕ) (hm : 1 ≤ m) (εtot : ℝ) (hε : 0 < εtot) (j : Fin m) :
    (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / optimalSplit m εtot j =
      2 * (2 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) / εtot := by
  have hD : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos m hm
  have hp : (0 : ℝ) < (2 : ℝ) ^ (j.val + 1) := pow_pos (by norm_num) _
  have h4 : (4 : ℝ) ^ (j.val + 1) = (2 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (j.val + 1) := by
    rw [← mul_pow]
    norm_num
  unfold optimalSplit
  rw [h4]
  field_simp

/-- (E8): the total cost at the optimal split. -/
theorem total_cost (m : ℕ) (hm : 1 ≤ m) (εtot : ℝ) (hε : 0 < εtot) :
    qdriftPhaseCost m (optimalSplit m εtot) =
      4 * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) ^ 2 / εtot := by
  unfold qdriftPhaseCost
  rw [Finset.sum_congr rfl (fun j _ => round_cost m hm εtot hε j)]
  have hterm : ∀ j : Fin m,
      2 * (2 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) / εtot =
        (2 : ℝ) ^ (j.val + 1) * (2 * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) / εtot) := by
    intro j
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul, sum_two_pow]
  ring

end QDriftE6E8Sol

theorem solution (m : ℕ) (hm : 1 ≤ m) (εtot : ℝ) (hε : 0 < εtot) :
    (∀ j, 0 < optimalSplit m εtot j) ∧ ∑ j, optimalSplit m εtot j = εtot ∧
    (∀ ε : Fin m → ℝ, (∀ j, 0 < ε j) → ∑ j, ε j = εtot →
      qdriftPhaseCost m (optimalSplit m εtot) ≤ qdriftPhaseCost m ε) ∧
    (∀ j : Fin m, (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / optimalSplit m εtot j =
      2 * (2 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) / εtot) ∧
    qdriftPhaseCost m (optimalSplit m εtot) = 4 * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) ^ 2 / εtot := by
  have hD : (0 : ℝ) < (2 : ℝ) ^ m - 1 := QDriftE6E8Sol.two_pow_sub_one_pos m hm
  have h2D : (0 : ℝ) < 2 * ((2 : ℝ) ^ m - 1) := mul_pos (by norm_num) hD
  -- positivity of the split
  have hpos : ∀ j, 0 < optimalSplit m εtot j := by
    intro j
    unfold optimalSplit
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j.val + 1) := pow_pos (by norm_num) _
    exact div_pos (mul_pos hε hp) h2D
  -- the split sums to `εtot`
  have hsum : ∑ j, optimalSplit m εtot j = εtot := by
    unfold optimalSplit
    rw [← Finset.sum_div, ← Finset.mul_sum, QDriftE6E8Sol.sum_two_pow]
    exact mul_div_cancel_right₀ εtot h2D.ne'
  -- minimality, by Sedrakyan's lemma
  have hmin : ∀ ε : Fin m → ℝ, (∀ j, 0 < ε j) → ∑ j, ε j = εtot →
      qdriftPhaseCost m (optimalSplit m εtot) ≤ qdriftPhaseCost m ε := by
    intro ε hεpos hεsum
    rw [QDriftE6E8Sol.total_cost m hm εtot hε]
    unfold qdriftPhaseCost
    have key := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin m))
      (fun j : Fin m => (2 : ℝ) ^ (j.val + 1) * Real.pi) (g := ε) (fun j _ => hεpos j)
    rw [hεsum, ← Finset.sum_mul, QDriftE6E8Sol.sum_two_pow] at key
    have hterm : ∀ j : Fin m,
        ((2 : ℝ) ^ (j.val + 1) * Real.pi) ^ 2 / ε j =
          (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / ε j := by
      intro j
      have h4 : (4 : ℝ) ^ (j.val + 1) = ((2 : ℝ) ^ (j.val + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h4, mul_pow]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)] at key
    calc 4 * Real.pi ^ 2 * ((2 : ℝ) ^ m - 1) ^ 2 / εtot
        = (2 * ((2 : ℝ) ^ m - 1) * Real.pi) ^ 2 / εtot := by ring
      _ ≤ ∑ j : Fin m, (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / ε j := key
  exact ⟨hpos, hsum, hmin, QDriftE6E8Sol.round_cost m hm εtot hε,
    QDriftE6E8Sol.total_cost m hm εtot hε⟩
