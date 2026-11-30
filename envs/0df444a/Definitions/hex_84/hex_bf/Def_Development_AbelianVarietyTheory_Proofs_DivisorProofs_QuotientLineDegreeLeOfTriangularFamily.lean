-- Prove2me | Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientLineDegreeLeOfTriangularFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientLineDegreeLeOfTriangularFamily
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:53:27.879618+00:00
-- url     : https://prove2.me/theorems/84bf6652-7970-5563-afce-d0aefdcc5040
-- title:
--   Quotient Line Degree Le Of Triangular Family
-- statement:
--   Definitions and structural lemmas for Quotient Line Degree Le Of Triangular Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientLineDegreeLeOfTriangularFamily.lean

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldOneVariableTranscendentalFiniteAndEStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_40.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceRestrictionExistsPowStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_2c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleAdelicMatrixFamilyPullbackExtensionStatement
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef.QuotLine
variable {k K : Type} [Field k] [Field K] [Algebra k K]
end GlobalTheory.Nef.QuotLine


