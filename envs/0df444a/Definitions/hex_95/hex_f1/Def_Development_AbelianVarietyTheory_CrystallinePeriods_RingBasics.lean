-- Prove2me | Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- name    : Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:27:58.906104+00:00
-- url     : https://prove2.me/theorems/95f18aab-4e00-5862-ab7d-3745b5f7f2ea
-- title:
--   Ring Basics
-- statement:
--   Definitions and structural lemmas for Ring Basics, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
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
namespace GlobalTheory.RingBasics
section Field
variable {p : ℕ} [Fact p.Prime]
end Field
section Explicit
variable (l : ℕ) [Fact l.Prime]
end Explicit
end GlobalTheory.RingBasics


