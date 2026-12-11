-- Prove2me | Definitions.hex_d4.hex_0c.Def_TGRZ_TG16a_MuSum
-- name    : TGRZ_TG16a_MuSum
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T11:40:49.292264+00:00
-- url     : https://prove2.me/theorems/d40c09ad-2709-56a6-80db-54c216f1fd89
-- title:
--   The two Moebius-sum bounds feeding the Type I estimate
-- statement:
--   The bounds |sum_{m<=U/q,(m,2q)=1} mu(m)/m| <= muBound U q and its logarithmic version.

import Mathlib
import Definitions.hex_f2.hex_58.Def_TGRZ_TG14_TypeILogProof
import Definitions.hex_40.hex_63.Def_TGRZ_TG15d_LiouvilleBound
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

open Real Finset Complex
open scoped ArithmeticFunction.Moebius
open TernaryGoldbach.Helfgott (eta2)

variable [Fact TernaryGoldbach.RamareMoebius]

theorem abs_muSum_one_le (hMoeb : ∀ {x : ℝ} {q : ℕ}, 1 ≤ q → (q : ℝ) < x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)) {U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) :
    |muSum U q (2 * q) fun _ => 1| ≤ muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have h1 : |muSum U q (2 * q) fun _ => 1| ≤ 1 := by
    have := Prelim.abs_sum_moebius_div_coprime_le_one (U / q) h2q
    simpa [muSum] using this
  unfold muBound
  split_ifs with h
  · refine le_min h1 ?_
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have h2 : ((2 * q : ℕ) : ℝ) < U / q := by
      push_cast; rw [lt_div_iff₀ hq0]; nlinarith
    have := hMoeb h2q h2
    have e1 : (muSum U q (2 * q) fun _ => 1) =
        ∑ n ∈ Icc 1 ⌊U / q⌋₊, (if Nat.Coprime n (2 * q) then (μ n : ℝ) / n else 0) := by
      simp [muSum]
    have e2 : U / q / ((2 * q : ℕ) : ℝ) = U / (2 * q ^ 2) := by push_cast; field_simp
    rw [e1]; refine this.trans (le_of_eq ?_)
    rw [e2]; push_cast; ring
  · exact h1

theorem abs_muSum_log_le (hMoeb : ∀ {x : ℝ} {q : ℕ}, 1 ≤ q → (q : ℝ) < x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)) {x U : ℝ} {q : ℕ} (hq : 1 ≤ q) (hU : 0 < U) (hUx : U ≤ x) :
    |muSum U q (2 * q) fun m => Real.log (x / (m * q))| ≤
      (2 * q / Nat.totient (2 * q) + 2.67) + Real.log (x / U) * muBound U q := by
  have h2q : 1 ≤ 2 * q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsplit : (muSum U q (2 * q) fun m => Real.log (x / (m * q))) =
      (∑ n ∈ Icc 1 ⌊U / q⌋₊, if Nat.Coprime n (2 * q) then (μ n : ℝ) / n * Real.log (U / q / n)
        else 0) + Real.log (x / U) * muSum U q (2 * q) (fun _ => 1) := by
    unfold muSum
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.1 hm).1
    split_ifs
    · dsimp only
      have hx0 : 0 < x := lt_of_lt_of_le hU hUx
      rw [show x / (m * q) = (U / q / m) * (x / U) by field_simp,
        Real.log_mul (by positivity) (by positivity)]
      ring
    · ring
  rw [hsplit]
  have h1 := Prelim.abs_sum_moebius_div_log_coprime_le (x := U / q) (by positivity) h2q
  have h2 := abs_muSum_one_le hMoeb hq hU
  have hl : 0 ≤ Real.log (x / U) := Real.log_nonneg (by rw [le_div_iff₀ hU]; linarith)
  push_cast at h1
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left h2 hl

end TernaryGoldbach.MinorArcs


