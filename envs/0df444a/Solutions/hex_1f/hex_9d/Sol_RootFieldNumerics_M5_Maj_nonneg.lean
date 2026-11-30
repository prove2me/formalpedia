-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:05:11.771228+00:00
-- url     : https://prove2.me/submissions/933dff60-7b65-4f33-8532-6e653a7289cf

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
namespace Maj
theorem _root_.solution {f : Polynomial ℝ} {c A : ℝ} (h : Maj f c A) : 0 ≤ c := by
  have := h 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at this
  exact (abs_nonneg _).trans this
end Maj
end RootFieldNumerics.M5
