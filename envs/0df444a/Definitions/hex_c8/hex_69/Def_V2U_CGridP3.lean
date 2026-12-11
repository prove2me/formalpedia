-- Prove2me | Definitions.hex_c8.hex_69.Def_V2U_CGridP3
-- name    : V2U_CGridP3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T14:30:15.822658+00:00
-- url     : https://prove2.me/theorems/c8695711-deee-5588-87ca-a26a0f3e15c8
-- title:
--   V2U_CGridP3
-- statement:
--   [H] v2 chain with c0 = 31.521: V2U_CGridP3

import Mathlib
import Definitions.hex_91.hex_5b.Def_V2N_CGridA0
import Definitions.hex_1a.hex_52.Def_V2O_CGridA2
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
namespace CGrid
example {A Lh v : ℕ} (hv : 1 ≤ v) (hL : 10 ^ 30 * Real.log v ≤ Lh) (hs : sqf v = true) :
    10 ^ 15 * (|(μ v : ℝ)| / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v) ≤ tm A Lh v := by
  have hh : tm A Lh v = bup A Lh v := by unfold tm; simp [hs]
  rw [hh]
  have hμℤ : |(μ v : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  have hμ : |(μ v : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs, ← Int.cast_one]; exact_mod_cast hμℤ
  have hb0 := betaf_nonneg' ((A : ℝ) / 1000) v
  have hv2 : (0 : ℝ) < ((v * v : ℕ) : ℝ) := by
    have : 0 < v * v := Nat.mul_pos hv hv
    exact_mod_cast this
  have h1 : |(μ v : ℝ)| / (v * v : ℕ) ≤ 1 / (v * v : ℕ) := by
    rw [div_le_div_iff_of_pos_right hv2]; exact hμ
  calc 10 ^ 15 * (|(μ v : ℝ)| / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v)
      ≤ 10 ^ 15 * (1 / (v * v : ℕ) * betaf ((A : ℝ) / 1000) v) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 hb0
    _ = 10 ^ 15 * (betaf ((A : ℝ) / 1000) v / (v * v : ℕ)) := by
        rw [one_div]; ring
    _ ≤ bup A Lh v := bup_spec hv hL

end CGrid
end TernaryGoldbach.Prelim


