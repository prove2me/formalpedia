-- Prove2me | Definitions.hex_2b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePiece
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePiece
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:13:25.904003+00:00
-- url     : https://prove2.me/theorems/2bab0fe9-0903-5300-b67a-7f74f3c57a35
-- title:
--   Linear System Hilbert Function Eq Finrank Cone Piece
-- statement:
--   Definitions and structural lemmas for Linear System Hilbert Function Eq Finrank Cone Piece, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSystemHilbertFunctionEqFinrankConePiece.lean

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
namespace GlobalTheory.DegCmp
end GlobalTheory.DegCmp


