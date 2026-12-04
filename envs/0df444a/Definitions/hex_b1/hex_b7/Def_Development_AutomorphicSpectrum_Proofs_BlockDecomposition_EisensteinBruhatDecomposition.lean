-- Prove2me | Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:48:04.825581+00:00
-- url     : https://prove2.me/theorems/b1b7f802-760b-5abd-901e-e327b9f7091d
-- title:
--   Eisenstein Bruhat Decomposition
-- statement:
--   Definitions and structural lemmas for Eisenstein Bruhat Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBruhatDecomposition.lean

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransformStatement
import Definitions.hex_93.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SameSpanTransferMatricesStatement
import Definitions.hex_e2.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
namespace GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
end GlobalTheory.CompanionTheory.BruhatCell


