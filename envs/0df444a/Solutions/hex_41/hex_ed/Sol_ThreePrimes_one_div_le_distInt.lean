-- Prove2me | solution 1 for ThreePrimes.one_div_le_distInt
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:20:30.338004+00:00
-- url     : https://prove2.me/submissions/6db033b6-81da-47d7-b2ae-4bd6cabfb108

import Mathlib
import Definitions.hex_b5.hex_f0.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes
theorem solution {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ distInt ((m : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold distInt
  set r := round ((m : ℝ) / n)
  have hne : m - r * n ≠ 0 := by
    intro h; exact hm ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - r * n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have : (m : ℝ) / n - r = ((m - r * n : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [this, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h1 hn'.le
