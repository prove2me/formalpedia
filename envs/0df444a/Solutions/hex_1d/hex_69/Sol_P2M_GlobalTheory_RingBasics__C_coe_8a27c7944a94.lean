-- Prove2me | solution 1 for P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:30.875075+00:00
-- url     : https://prove2.me/submissions/f99571a8-f88a-4910-b3e2-f74e138d21de

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671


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
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.RingBasics
theorem _root_.solution (g : Per.Gq p) (x : Per.Qb p) :
    Per.σC g (x : ℂ_[p]) = ((g x : Per.Qb p) : ℂ_[p]) := by
  first | exact @FrobeniusComplexCoe.Bridge.RingBasics.σC_coe | exact FrobeniusComplexCoe.Bridge.RingBasics.σC_coe .. | (intros; apply FrobeniusComplexCoe.Bridge.RingBasics.σC_coe <;> assumption)
end GlobalTheory.RingBasics
