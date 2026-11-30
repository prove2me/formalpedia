-- Prove2me | solution 1 for NUS.lin_le_one_sub_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:38:51.834191+00:00
-- url     : https://prove2.me/submissions/959c864d-dda5-4a16-8d6d-03ef4157d76a

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Theorems.hex_d1.hex_ba.Thm_NUS_one_sub_pow_le_inv

set_option autoImplicit false
open NUS
universe u
namespace NUS
theorem _root_.solution {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {d : ℕ}
    (hd : θ * d ≤ 1) : θ * d / 2 ≤ 1 - (1 - θ) ^ d := by
  have h := one_sub_pow_le_inv hθ0 hθ1 d
  have hpos : (0 : ℝ) < 1 + θ * d := by positivity
  have hd0 : (0 : ℝ) ≤ θ * d := by positivity
  have h2 : (1 : ℝ) / (1 + θ * d) ≤ 1 - θ * d / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith
end NUS
