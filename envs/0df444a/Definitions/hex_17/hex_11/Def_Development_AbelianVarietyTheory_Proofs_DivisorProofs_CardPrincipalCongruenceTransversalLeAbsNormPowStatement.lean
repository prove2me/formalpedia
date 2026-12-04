-- Prove2me | Definitions.hex_17.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPrincipalCongruenceTransversalLeAbsNormPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPrincipalCongruenceTransversalLeAbsNormPowStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:25:01.072798+00:00
-- url     : https://prove2.me/theorems/1711ac80-98c4-53b1-abb2-f56b0c4351f5
-- title:
--   Card Principal Congruence Transversal Le Abs Norm Pow Statement
-- statement:
--   Definitions and structural lemmas for Card Principal Congruence Transversal Le Abs Norm Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardPrincipalCongruenceTransversalLeAbsNormPowStatement.lean

import Mathlib
import Definitions.hex_4f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPrincipalCongruenceTransversalLeAbsNormPow
import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)


