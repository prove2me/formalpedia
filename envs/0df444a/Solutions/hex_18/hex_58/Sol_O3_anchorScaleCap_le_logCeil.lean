-- Prove2me | solution 1 for O3.anchorScaleCap_le_logCeil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:51.7358+00:00
-- url     : https://prove2.me/submissions/29ed15a6-6cbe-43be-b965-e8ade5ec05c6

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor

set_option autoImplicit true
open O3
open Stage3Anchor
namespace O3
theorem _root_.solution {M₀ L : ℝ}
    (hM₀ : 0 < M₀) (hL : 0 < L) :
    anchorScaleCap M₀ L hM₀ ≤ Nat.ceil (Real.logb 2 (L / M₀)) := by
  apply Nat.find_min'
  have hr : 0 < L / M₀ := div_pos hL hM₀
  have hlog : Real.logb 2 (L / M₀) ≤
      (Nat.ceil (Real.logb 2 (L / M₀)) : ℝ) := Nat.le_ceil _
  have hratio : L / M₀ ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 (L / M₀)) := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hr).mp hlog
  rw [anchorScale, ← div_le_iff₀ hM₀]
  exact hratio
end O3
