-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.TOP.geomRatioBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:40:05.172685+00:00
-- url     : https://prove2.me/submissions/bec6a725-024b-4de3-9da2-b8a709f0bca6

import Definitions.hex_0b.hex_e0.Def_Formalism_PadicSubsetSums_CentralIdempotents_ResidueAvoidanceOfPrimes
import Definitions.hex_75.hex_d3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TOPSgRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.TOP
namespace Formalism.IrreducibleCountingLemmas.TOP
theorem _root_.solution : SgRange := by
  intro ℓ s b H hH h1 h2 h3
  have hs0 : (0 : ℝ) < s - 1 := by linarith
  have hlt : s - 1 < (ℓ : ℝ) - 1 := by linarith
  have hl0 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hspos : (0 : ℝ) < s := by linarith
  have step1 : H / ((ℓ : ℝ) - 1) ≤ H / (s - 1) := by
    rw [div_le_div_iff₀ hl0 hs0]
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hH]
  have step2 : H / (s - 1) ≤ 2 * b / s := by
    rw [div_le_div_iff₀ hs0 hspos]
    linarith
  exact step1.trans step2
end Formalism.IrreducibleCountingLemmas.TOP
