-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.rpow_neg_le_two_pow_inv_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:35:08.993266+00:00
-- url     : https://prove2.me/submissions/735d38a4-63b1-428c-80c5-8d807bcc42fe

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain Ideal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 2 ≤ s) :
    (n : ℝ) ^ (-s) ≤ 2 ^ (2 - s) * ((n : ℝ) ^ 2)⁻¹ := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) ^ (-s) = (n : ℝ) ^ (2 - s) * ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos zero_lt_two hn2 (by linarith)) (by positivity)
end Formalism.MainNotions.BridgeLemma
