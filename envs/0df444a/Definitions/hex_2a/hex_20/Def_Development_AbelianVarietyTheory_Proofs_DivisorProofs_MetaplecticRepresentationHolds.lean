-- Prove2me | Definitions.hex_2a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticRepresentationHolds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticRepresentationHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T00:01:16.668636+00:00
-- url     : https://prove2.me/theorems/2a2088a0-9c2d-46a1-a7c0-f24bcb5dd8ca
-- title:
--   Metaplectic Representation Holds
-- statement:
--   Definitions and structural lemmas for Metaplectic Representation Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetaplecticRepresentationHolds.lean

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Definitions.hex_ff.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumMatrixCoefficientSqStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSymplecticFixesSiegelPointIStatement
import Definitions.hex_f6.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetaplecticCoverWeilRepresentationStatement
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerProductEuclideanModelsAgreeStatement
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSiegelUpperHalfSpaceNegMulInvSymplecticStatement
import Definitions.hex_1f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticHolPartDetNeZeroAndIsSymmStatement
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzL2EuclideanIdentificationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Complex GlobalTheory.RealWeil
open scoped Real SchwartzMap ComplexConjugate
namespace GlobalTheory
end GlobalTheory


