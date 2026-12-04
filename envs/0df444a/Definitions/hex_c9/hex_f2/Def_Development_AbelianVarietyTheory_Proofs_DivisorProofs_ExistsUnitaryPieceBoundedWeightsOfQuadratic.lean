-- Prove2me | Definitions.hex_c9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadratic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadratic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:27:23.025478+00:00
-- url     : https://prove2.me/theorems/c9f232d8-93a0-5bcb-8889-5dd318239978
-- title:
--   Exists Unitary Piece Bounded Weights Of Quadratic
-- statement:
--   Definitions and structural lemmas for Exists Unitary Piece Bounded Weights Of Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPieceBoundedWeightsOfQuadratic.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymNegTSwap
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirCommuteSameBlockUnitStatement
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement
import Definitions.hex_26.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnitaryDiagonalLeOfEigenvalueBoundStatement
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalEigenvalueLeOfCasimirNearMinStatement
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceOfLeStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
namespace GlobalTheory.HoweR
end GlobalTheory.HoweR


