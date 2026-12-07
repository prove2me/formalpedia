-- Prove2me | Definitions.hex_69.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberTwistedTupleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberTwistedTupleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:15:17.514929+00:00
-- url     : https://prove2.me/theorems/69c36dec-6c33-5858-af5b-af33658bd792
-- title:
--   Exists Bottom Pair Small Member Twisted Tuple Statement
-- statement:
--   Definitions and structural lemmas for Exists Bottom Pair Small Member Twisted Tuple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomPairSmallMemberTwistedTupleStatement.lean

import Mathlib
import Definitions.hex_9e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairSmallMemberTwistedTuple
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)


