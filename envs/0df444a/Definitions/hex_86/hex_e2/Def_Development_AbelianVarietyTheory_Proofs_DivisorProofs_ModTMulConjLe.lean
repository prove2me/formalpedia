-- Prove2me | Definitions.hex_86.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTMulConjLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModTMulConjLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:09.701579+00:00
-- url     : https://prove2.me/theorems/86e2b77d-7a95-51a8-bb62-c9eccb941d9b
-- title:
--   Mod TMul Conj Le
-- statement:
--   Definitions and structural lemmas for Mod TMul Conj Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModTMulConjLe.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormEqOfTwoOver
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
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
namespace GlobalTheory.BotPairSmallTw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
end GlobalTheory.BotPairSmallTw
end


