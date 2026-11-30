-- Prove2me | Definitions.hex_bd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHoweDualityIntertwinerUnitaryPairLocal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHoweDualityIntertwinerUnitaryPairLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T20:47:29.660658+00:00
-- url     : https://prove2.me/theorems/bd2f8347-45ee-514e-9e3b-4660cf6522a9
-- title:
--   Exists Howe Duality Intertwiner Unitary Pair Local
-- statement:
--   Definitions and structural lemmas for Exists Howe Duality Intertwiner Unitary Pair Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHoweDualityIntertwinerUnitaryPairLocal.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitaryStatement
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct InnerProductSpace
noncomputable section
namespace GlobalTheory.CompactHowe.Lift
open MvPolynomial
end GlobalTheory.CompactHowe.Lift
namespace GlobalTheory.CompactHowe
open Contraction Lift
end GlobalTheory.CompactHowe


