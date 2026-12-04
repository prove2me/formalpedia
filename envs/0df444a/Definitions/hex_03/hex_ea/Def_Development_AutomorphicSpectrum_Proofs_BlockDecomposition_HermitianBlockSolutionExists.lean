-- Prove2me | Definitions.hex_03.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:23:47.531819+00:00
-- url     : https://prove2.me/theorems/03ea88a5-f05d-5e6f-8c60-83422a7e3a8c
-- title:
--   Hermitian Block Solution Exists
-- statement:
--   Definitions and structural lemmas for Hermitian Block Solution Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianBlockSolutionExists.lean

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
namespace GlobalTheory.CompanionTheory.BruhatCell
section Sel
variable {K : Type} [Field K]
def selE (K : Type) [Field K] (r n : ℕ) : Matrix (Fin r) (Fin n) K :=
  fun i j => if (j : ℕ) = i then 1 else 0
end Sel
end GlobalTheory.CompanionTheory.BruhatCell


