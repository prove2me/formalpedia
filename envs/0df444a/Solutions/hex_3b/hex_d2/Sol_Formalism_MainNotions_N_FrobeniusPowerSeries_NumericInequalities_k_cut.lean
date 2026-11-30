-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities.k_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:31.928315+00:00
-- url     : https://prove2.me/submissions/ceebe986-397c-49fc-a20a-f2d0561c0cdc

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
variable {x : ℝ}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
theorem _root_.solution (hx : 11 ≤ x) :
    (x - 1)⁻¹ - x⁻¹ + (x - 1)⁻¹ ^ 2 * (x - 2)⁻¹ ≤ 5 / 4 * x⁻¹ ^ 2 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x - 2 := by linarith
  have h : 0 ≤ x - 11 := by linarith
  have n0 : x ≠ 0 := h0.ne'
  have n1 : x - 1 ≠ 0 := h1.ne'
  have n2 : x - 2 ≠ 0 := h2.ne'
  have e : 5 / 4 * x⁻¹ ^ 2 - ((x - 1)⁻¹ - x⁻¹ + (x - 1)⁻¹ ^ 2 * (x - 2)⁻¹) = (x ^ 3 - 12 * x ^ 2 + 17 * x - 10) / (4 * x ^ 2 * (x - 1) ^ 2 * (x - 2)) := by
    field_simp <;> ring
  have hd : 0 ≤ 5 / 4 * x⁻¹ ^ 2 - ((x - 1)⁻¹ - x⁻¹ + (x - 1)⁻¹ ^ 2 * (x - 2)⁻¹) := by
    rw [e]
    exact div_nonneg (by nlinarith [h, mul_nonneg h h, mul_nonneg (mul_nonneg h h) h]) (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) h2.le)
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.NumericInequalities
