-- Prove2me | Definitions.hex_1e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelMovesCosetVectorIntegralPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelMovesCosetVectorIntegralPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:05:09.25355+00:00
-- url     : https://prove2.me/theorems/1e7da8a6-d6ec-5399-b4bd-e733b25bb638
-- title:
--   Block Level Moves Coset Vector Integral Point
-- statement:
--   Definitions and structural lemmas for Block Level Moves Coset Vector Integral Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockLevelMovesCosetVectorIntegralPoint.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdeal
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_29.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitaryBlockLevelUnitBlockStatement
import Definitions.hex_f0.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixCongrAdelicMatrixModNatStatement
import Definitions.hex_f3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminantStatement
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
noncomputable section
namespace GlobalTheory.FunObj.CosetMove
end GlobalTheory.FunObj.CosetMove


