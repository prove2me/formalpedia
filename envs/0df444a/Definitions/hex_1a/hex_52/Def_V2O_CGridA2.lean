-- Prove2me | Definitions.hex_1a.hex_52.Def_V2O_CGridA2
-- name    : V2O_CGridA2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T14:03:44.025253+00:00
-- url     : https://prove2.me/theorems/1a52ab49-d033-5008-92e7-a8a792ab0fcd
-- title:
--   V2O_CGridA2
-- statement:
--   [H] v2 chain with c0 = 31.521: V2O_CGridA2

import Mathlib
import Definitions.hex_91.hex_5b.Def_V2N_CGridA0
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
theorem bup_spec {A Lh v : ℕ} (hv : 1 ≤ v) (hL : 10 ^ 30 * Real.log v ≤ Lh) :
    10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ)) ≤ bup A Lh v := by
  have hvv : (0 : ℝ) < ((v * v : ℕ) : ℝ) := by
    have : 0 < v * v := Nat.mul_pos hv hv
    exact_mod_cast this
  have hb0 := betaf_nonneg' ((A : ℝ) / 1000) v
  have h5 : 10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ)) ≤ c5 v := by
    have hb5 : betaf ((A : ℝ) / 1000) v ≤ 5 / 3 := by
      unfold betaf; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hc := cdiv_ge (5 * 10 ^ 15) (3 * v * v) (by positivity)
    have e : ((5 * 10 ^ 15 : ℕ) : ℝ) / ((3 * v * v : ℕ) : ℝ) =
        10 ^ 15 * (5 / 3 / ((v * v : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [e] at hc
    unfold c5
    calc 10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ))
        ≤ 10 ^ 15 * (5 / 3 / ((v * v : ℕ) : ℝ)) := by gcongr
      _ ≤ _ := hc
  unfold bup
  split_ifs with hc
  · rw [Nat.cast_min]
    refine le_min h5 ?_
    have hlog : 2 * Real.log v < (A : ℝ) / 1000 := by
      have : (2000 * Lh : ℝ) < A * 10 ^ 30 := by exact_mod_cast hc
      have hLh : (Lh : ℝ) ≥ 10 ^ 30 * Real.log v := hL
      rw [lt_div_iff₀ (by norm_num)]; nlinarith
    have hden : (0 : ℝ) < (A : ℝ) * 10 ^ 30 - 2000 * Lh := by
      have : (2000 * Lh : ℝ) < A * 10 ^ 30 := by exact_mod_cast hc
      linarith
    have hb : betaf ((A : ℝ) / 1000) v ≤ 990 * 10 ^ 30 / ((A : ℝ) * 10 ^ 30 - 2000 * Lh) := by
      unfold betaf
      rw [ite_eq_left hlog]
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by linarith) hden]
      have hLh : (Lh : ℝ) ≥ 10 ^ 30 * Real.log v := hL
      nlinarith
    have hsub : ((A * 10 ^ 30 - 2000 * Lh : ℕ) : ℝ) = (A : ℝ) * 10 ^ 30 - 2000 * Lh := by
      rw [Nat.cast_sub hc.le]; push_cast; ring
    have hpos : 0 < (A * 10 ^ 30 - 2000 * Lh) * v * v := by
      have : 0 < A * 10 ^ 30 - 2000 * Lh := by omega
      positivity
    have hcd := cdiv_ge (990 * 10 ^ 30 * 10 ^ 15) ((A * 10 ^ 30 - 2000 * Lh) * v * v) hpos
    have e : ((990 * 10 ^ 30 * 10 ^ 15 : ℕ) : ℝ) / (((A * 10 ^ 30 - 2000 * Lh) * v * v : ℕ) : ℝ) =
        10 ^ 15 * (990 * 10 ^ 30 / ((A : ℝ) * 10 ^ 30 - 2000 * Lh) / ((v * v : ℕ) : ℝ)) := by
      have hd : (((A * 10 ^ 30 - 2000 * Lh) * v * v : ℕ) : ℝ) =
          ((A : ℝ) * 10 ^ 30 - 2000 * Lh) * ((v * v : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hsub]; push_cast; ring
      rw [hd]
      push_cast
      field_simp
      norm_num
    rw [e] at hcd
    calc 10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ))
        ≤ 10 ^ 15 * (990 * 10 ^ 30 / ((A : ℝ) * 10 ^ 30 - 2000 * Lh) / ((v * v : ℕ) : ℝ)) := by
          gcongr
      _ ≤ _ := hcd
  · exact h5

end CGrid
end TernaryGoldbach.Prelim


