-- Prove2me | Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:55:15.279743+00:00
-- url     : https://prove2.me/theorems/e33a5e9b-6b67-5d47-b39a-ba979eb85fa7
-- title:
--   Iwasawa Decomposition Admissible Family
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomposition Admissible Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionAdmissibleFamily.lean

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
namespace GlobalTheory.IwaFam
open Matrix
variable {k F : Type} [Field k] [Field F] [Algebra k F]
end GlobalTheory.IwaFam


