-- Prove2me | Definitions.hex_fc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumMetricEqGramAtInfinitePlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:11:02.527866+00:00
-- url     : https://prove2.me/theorems/fcc65bfa-d1b8-5b2e-8488-8aa1bcac27c4
-- title:
--   Class Sum Metric Eq Gram At Infinite Place
-- statement:
--   Definitions and structural lemmas for Class Sum Metric Eq Gram At Infinite Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSumMetricEqGramAtInfinitePlace.lean

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
open Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.ClassSumCoord
end GlobalTheory.ClassSumCoord


