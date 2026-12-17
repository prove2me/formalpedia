-- Prove2me | solution 1 for GlobalTheory.T.ring_bound_of_deep_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:45:35.534098+00:00
-- url     : https://prove2.me/submissions/c82829b5-5fa1-4b74-8f68-66902f7233b5

import Mathlib
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingBoundOfDeepGood
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingBoundOfDeepGoodStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_CovTop_RingStep_ring_of
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → Gram → DeepGood → Ring := by
  first | exact @GlobalTheory.CovTop.RingStep.ring_of | exact GlobalTheory.CovTop.RingStep.ring_of | (intros; apply GlobalTheory.CovTop.RingStep.ring_of <;> assumption)
end _root_.GlobalTheory.T
