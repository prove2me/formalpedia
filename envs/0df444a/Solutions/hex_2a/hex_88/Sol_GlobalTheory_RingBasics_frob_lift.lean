-- Prove2me | solution 1 for GlobalTheory.RingBasics.frob_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:31:36.792451+00:00
-- url     : https://prove2.me/submissions/d11a9e52-1e88-4592-a846-92e13dd7cd1b

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_d3.hex_42.Thm_WittFrobeniusLift_Bridge_RingBasics_frob_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.RingBasics
theorem _root_.solution (x : Per.Ainf l) : ∃ z : Per.Ainf l, Per.φA l x = x ^ l + (l : Per.Ainf l) * z := by
  first | exact @WittFrobeniusLift.Bridge.RingBasics.frob_lift | exact WittFrobeniusLift.Bridge.RingBasics.frob_lift .. | (intros; apply WittFrobeniusLift.Bridge.RingBasics.frob_lift <;> assumption)
end GlobalTheory.RingBasics
