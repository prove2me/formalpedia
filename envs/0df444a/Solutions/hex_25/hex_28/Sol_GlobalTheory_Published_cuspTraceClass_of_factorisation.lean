-- Prove2me | solution 1 for GlobalTheory.Published.cuspTraceClass_of_factorisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:08.728816+00:00
-- url     : https://prove2.me/submissions/233589e7-c87d-41f6-a841-0595eb4be198

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspDiscreteDecompositionOfDecay
import Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspidalModerateGrowthRapidDecayStatement
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspTraceClassOfFactorisation
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_Published_cuspTraceClass_of_decay
import Theorems.hex_04.hex_f4.Thm_GlobalTheory_T_cuspidal_moderateGrowth_rapidDecay


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : DixmierMalliavinFactorisation → CuspTraceClass :=
  fun h => cuspTraceClass_of_decay GlobalTheory.T.cuspidal_moderateGrowth_rapidDecay h
end GlobalTheory.Published
