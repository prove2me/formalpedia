-- Prove2me | solution 1 for HKOT23.BHH.doubled_window_gap_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:57.374895+00:00
-- url     : https://prove2.me/submissions/d631e27d-d922-4774-8c9b-83c8695fd83f

import Mathlib
import Theorems.hex_c2.hex_1a.Thm_HKOT23_BHH_doubled_window_mixing_margin
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (ell : ℕ) (hell : 0 < ell)
    (gamma : ℝ) (hgamma : 0 ≤ gamma) :
    gamma/(32*(ell:ℝ)) ≤ gamma/(2*ell:ℕ)*
      (1-(1/(2*Real.sqrt (ell:ℝ)))*Real.sqrt (2*ell:ℕ))^2 := by
  have hL : 0 < (ell:ℝ) := Nat.cast_pos.mpr hell
  have hm := HKOT23.BHH.doubled_window_mixing_margin ell hell
  have hq : (1/4:ℝ) ≤ 1-(1/(2*Real.sqrt (ell:ℝ)))*Real.sqrt (2*ell:ℕ) := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hq 2
  calc
    _ = gamma/(2*ell:ℕ)*(1/4:ℝ)^2 := by
      simp only [Nat.cast_mul,Nat.cast_ofNat]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
