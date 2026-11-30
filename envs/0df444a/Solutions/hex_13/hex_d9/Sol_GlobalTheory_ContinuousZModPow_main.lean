-- Prove2me | solution 1 for GlobalTheory.ContinuousZModPow.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:14.089969+00:00
-- url     : https://prove2.me/submissions/23217cfb-e7ab-4ebe-a4a9-5618e5fec46f

import Mathlib
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToZModPow
import Theorems.hex_b7.hex_db.Thm_GlobalTheory_ContinuousZModPow_continuous_toZModPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ContinuousZModPow
namespace GlobalTheory.ContinuousZModPow
theorem _root_.solution : ∀ (l : ℕ) [hl : Fact (Nat.Prime l)] (n : ℕ),
    Continuous (⇑(PadicInt.toZModPow n) : ℤ_[l] → ZMod (l ^ n)) := by
  intro l _ n
  exact continuous_toZModPow l n
end GlobalTheory.ContinuousZModPow
