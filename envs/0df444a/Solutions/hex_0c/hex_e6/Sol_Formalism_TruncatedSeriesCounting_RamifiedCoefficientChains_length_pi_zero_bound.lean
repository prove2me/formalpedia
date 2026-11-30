-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.length_pi_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:12.279058+00:00
-- url     : https://prove2.me/submissions/d3ee2937-09fc-41b7-861b-0e338b938910

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_61.hex_25.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_SubSmulOneInjective
import Theorems.hex_c1.hex_b4.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_len_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Module
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
theorem _root_.solution : LenPi0 := by
  intro O _ _ _ R _ _ _ _ ℓ hℓ q hq
  obtain ⟨n, hn⟩ := hq
  exact len_main ℓ hℓ n R q (by rw [pow_succ, hn, zero_mul])
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
