-- Prove2me | solution 1 for GlobalTheory.T.continuous_afP_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:44.695241+00:00
-- url     : https://prove2.me/submissions/d013d91e-0954-4af8-9a77-7df7b01c2b34

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestr
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_09.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestrStatement
import Theorems.hex_2b.hex_1e.Thm_GlobalTheory_LKTrip_AfP_continuous_restr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ), Continuous (GlobalTheory.LKTrip.AfP.restr p) := by
  first | (exact @GlobalTheory.LKTrip.AfP.continuous_restr) | (exact GlobalTheory.LKTrip.AfP.continuous_restr) | (intros; apply GlobalTheory.LKTrip.AfP.continuous_restr  <;> assumption)
end _root_.GlobalTheory.T
