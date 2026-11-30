-- Prove2me | Definitions.hex_00.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharacters
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetInducedTwoCharacters
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:06:13.119184+00:00
-- url     : https://prove2.me/theorems/00059ce2-5a11-5630-85b7-ecd54bb4248c
-- title:
--   Jacquet Induced Two Characters
-- statement:
--   Definitions and structural lemmas for Jacquet Induced Two Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetInducedTwoCharacters.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_2d.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationUniqueSubquotientStatement
import Definitions.hex_b5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiagStatement
import Definitions.hex_64.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorScalarDiagonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.SmGL.Bernstein
end GlobalTheory.CompanionTheory.SmGL.Bernstein


