-- Prove2me | Definitions.hex_e5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVanishingLevelUnitBlockMulInvStabStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVanishingLevelUnitBlockMulInvStabStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:04:04.535601+00:00
-- url     : https://prove2.me/theorems/e5d9b16e-ffe9-5488-abad-016a2e13faa1
-- title:
--   Block Vanishing Level Unit Block Mul Inv Stab Statement
-- statement:
--   Definitions and structural lemmas for Block Vanishing Level Unit Block Mul Inv Stab Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockVanishingLevelUnitBlockMulInvStabStatement.lean

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVanishingLevelUnitBlockMulInvStab
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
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


