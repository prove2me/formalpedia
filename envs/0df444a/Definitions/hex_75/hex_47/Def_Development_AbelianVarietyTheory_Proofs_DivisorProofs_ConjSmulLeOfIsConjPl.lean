-- Prove2me | Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulLeOfIsConjPl
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:01:59.869457+00:00
-- url     : https://prove2.me/theorems/7547f29d-970a-56c0-9e1e-0f8c0a9575af
-- title:
--   Conj Smul Le Of Is Conj Pl
-- statement:
--   Definitions and structural lemmas for Conj Smul Le Of Is Conj Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjSmulLeOfIsConjPl.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridNuUnitTrivial
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondESupConj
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
namespace GlobalTheory.BotPairSmall.CondXi
open GlobalTheory.Mem.Col2.SplitChar
end GlobalTheory.BotPairSmall.CondXi
end


