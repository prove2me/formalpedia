-- Prove2me | Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:43.34736+00:00
-- url     : https://prove2.me/theorems/c44dfbcf-ea35-517e-91b9-c02775701608
-- title:
--   Exists Local Howe Contraction Compact Unitary
-- statement:
--   Definitions and structural lemmas for Exists Local Howe Contraction Compact Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalHoweContractionCompactUnitary.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversedStatement
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeightStatement
import Definitions.hex_d9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTensorTypesIntertwinerMatrixPolynomialsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompactHowe.Contraction
open MvPolynomial ReciprocityTheory.PGsh
variable {N n : ℕ}
end GlobalTheory.CompactHowe.Contraction
namespace GlobalTheory.CompactHowe
open Contraction ReciprocityTheory.PGsh
end GlobalTheory.CompactHowe
end


