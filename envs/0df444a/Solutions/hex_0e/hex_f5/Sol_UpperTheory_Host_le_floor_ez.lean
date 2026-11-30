-- Prove2me | solution 1 for UpperTheory.Host.le_floor_ez
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:27.405117+00:00
-- url     : https://prove2.me/submissions/e48cd059-597e-408b-a5c5-ff8d46aee67d

import Mathlib
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Host
open Formalism.BasicNotions
namespace UpperTheory.Host
theorem _root_.solution (s : Scale) {c : ℝ} (hc : 0 < c) (hce : c ≤ s.ez) (B : ℕ) (hx : (B : ℝ) ^ (5 / c) ≤ s.x) :
    B ≤ ⌊s.x ^ (s.ez / 5)⌋₊ := by
  refine Nat.le_floor ?_
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have e : (B : ℝ) = ((B : ℝ) ^ (5 / c)) ^ (c / 5) := by
    rw [← Real.rpow_mul hB, show 5 / c * (c / 5) = 1 by field_simp, Real.rpow_one]
  calc (B : ℝ) = ((B : ℝ) ^ (5 / c)) ^ (c / 5) := e
    _ ≤ s.x ^ (c / 5) := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hx (by positivity)
    _ ≤ s.x ^ (s.ez / 5) := Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le (by linarith)
end UpperTheory.Host
