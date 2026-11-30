-- Prove2me | solution 1 for GlobalTheory.padicAlgCl_norm_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:17.989018+00:00
-- url     : https://prove2.me/submissions/f3107070-bf34-44c1-b249-a77a185546b6

import Mathlib
import Definitions.hex_0c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilOrbitalMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (q : ℕ) [Fact q.Prime] (c : ℚ) :
    ‖(c : PadicAlgCl q)‖ = ‖((c : ℚ) : ℚ_[q])‖ := by
  rw [← PadicAlgCl.norm_extends q (c : ℚ_[q]), map_ratCast]
end GlobalTheory
