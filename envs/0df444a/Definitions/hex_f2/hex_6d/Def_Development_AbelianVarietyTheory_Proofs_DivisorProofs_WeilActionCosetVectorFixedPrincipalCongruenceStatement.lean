-- Prove2me | Definitions.hex_f2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorFixedPrincipalCongruenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorFixedPrincipalCongruenceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:07:34.178976+00:00
-- url     : https://prove2.me/theorems/f26defc6-9e8c-52dc-bd0f-15f65ad7c4eb
-- title:
--   Weil Action Coset Vector Fixed Principal Congruence Statement
-- statement:
--   Definitions and structural lemmas for Weil Action Coset Vector Fixed Principal Congruence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilActionCosetVectorFixedPrincipalCongruenceStatement.lean

import Mathlib
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorFixedPrincipalCongruence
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


