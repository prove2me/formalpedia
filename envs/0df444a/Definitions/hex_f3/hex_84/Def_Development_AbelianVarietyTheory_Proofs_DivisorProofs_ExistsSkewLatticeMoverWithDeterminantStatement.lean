-- Prove2me | Definitions.hex_f3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:12.238614+00:00
-- url     : https://prove2.me/theorems/f3840042-3abe-5252-a680-512bc9c9092c
-- title:
--   Exists Skew Lattice Mover With Determinant Statement
-- statement:
--   Definitions and structural lemmas for Exists Skew Lattice Mover With Determinant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewLatticeMoverWithDeterminantStatement.lean

import Mathlib
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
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


