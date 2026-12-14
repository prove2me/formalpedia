-- Prove2me | solution 1 for Kakeya.sin_pi_div_fin_ne
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:06:16.649784+00:00
-- url     : https://prove2.me/submissions/ba8c4e4a-1a36-4b48-80b4-30b1a184ec48

import Mathlib
import Theorems.hex_ef.hex_1c.Thm_Kakeya_sin_abs_lower

open MeasureTheory Set

namespace Kakeya




end Kakeya


open MeasureTheory Set

open Kakeya



lemma solution {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    Real.sin (Real.pi * ((j : ℝ) - (i : ℝ)) / N) ≠ 0 := by
  intro h0
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set m : ℝ := (j : ℝ) - (i : ℝ) with hm
  have hi1 : (i : ℝ) < N := by exact_mod_cast i.isLt
  have hj1 : (j : ℝ) < N := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hm0 : m ≠ 0 := by
    intro h
    apply hij
    have : (j : ℝ) = (i : ℝ) := by rw [hm] at h; linarith
    exact Fin.ext (by exact_mod_cast this.symm)
  have hi2 : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have hnat : (i : ℕ) + 1 ≤ N := i.isLt
    have : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hj2 : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have hnat : (j : ℕ) + 1 ≤ N := j.isLt
    have : ((j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hmN1 : |m| ≤ (N : ℝ) - 1 := by rw [hm, abs_le]; constructor <;> linarith
  have hmpos : 0 < |m| := abs_pos.mpr hm0
  have hmin : 0 < min |m| ((N : ℝ) - |m|) := lt_min hmpos (by linarith)
  have hlow := sin_abs_lower hN (m := m) (by linarith [hmN1])
  rw [h0, abs_zero] at hlow
  have hpos : 0 < 2 * min |m| ((N : ℝ) - |m|) / N := div_pos (mul_pos two_pos hmin) hN'
  linarith
