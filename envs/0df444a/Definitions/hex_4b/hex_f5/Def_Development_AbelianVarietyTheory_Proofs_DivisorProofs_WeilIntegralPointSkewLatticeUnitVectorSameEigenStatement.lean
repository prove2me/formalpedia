-- Prove2me | Definitions.hex_4b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigenStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:37:32.27317+00:00
-- url     : https://prove2.me/theorems/4bf53250-75e5-5d53-9886-9de91050c9af
-- title:
--   Weil Integral Point Skew Lattice Unit Vector Same Eigen Statement
-- statement:
--   Definitions and structural lemmas for Weil Integral Point Skew Lattice Unit Vector Same Eigen Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilIntegralPointSkewLatticeUnitVectorSameEigenStatement.lean

import Mathlib
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigen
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


