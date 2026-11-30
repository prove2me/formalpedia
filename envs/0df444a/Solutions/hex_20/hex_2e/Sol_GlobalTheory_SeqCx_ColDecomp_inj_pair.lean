-- Prove2me | solution 1 for GlobalTheory.SeqCx.ColDecomp.inj_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:37.905385+00:00
-- url     : https://prove2.me/submissions/6d7b5566-f2bd-4379-937e-6c09d08537f2

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_1b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqVerticalCycleIsBoundaryOfSlicesExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.ColDecomp
namespace GlobalTheory.SeqCx.ColDecomp
theorem _root_.solution {V W : Type} (l : List V) : Function.Injective (fun w : List W => (l, w)) := by
  intro u v h
  exact (Prod.mk.inj h).2
end GlobalTheory.SeqCx.ColDecomp
