-- Prove2me | solution 1 for GlobalTheory.SeqCx.OneTermEnd.bd_single_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:49.365373+00:00
-- url     : https://prove2.me/submissions/123d2821-bb59-46a2-af7c-092362618881

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical
namespace GlobalTheory.SeqCx.OneTermEnd
theorem _root_.solution (V : Type) (u : V) :
    bd V (Finsupp.single [u] 1) = Finsupp.single ([] : List V) 1 := by
  simp [bd, Finsupp.linearCombination_single]
end GlobalTheory.SeqCx.OneTermEnd
