-- Prove2me | Definitions.hex_88.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdeal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:29:13.49309+00:00
-- url     : https://prove2.me/theorems/8888cc18-f771-5522-863c-43fc17976676
-- title:
--   Exists Max Level Unitary Congr Mod Ideal
-- statement:
--   Definitions and structural lemmas for Exists Max Level Unitary Congr Mod Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLevelUnitaryCongrModIdeal.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLimitPowersIntegralAdeles
import Definitions.hex_5f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryGlueIdempotent
import Definitions.hex_93.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentDivisibleCongruent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
namespace GlobalTheory.MaxLevelLift
end GlobalTheory.MaxLevelLift


