-- Prove2me | Definitions.hex_06.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFormulaPolynomialGen
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFormulaPolynomialGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:56:07.71758+00:00
-- url     : https://prove2.me/theorems/06b19e26-800d-5740-8644-e78551569967
-- title:
--   Unramified Formula Polynomial Gen
-- statement:
--   Definitions and structural lemmas for Unramified Formula Polynomial Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean

import Mathlib
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_41.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardPreimageHom
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_d1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterOrthogonality
import Definitions.hex_6d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianRepCountFourierExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.LocalDens Filter Topology Polynomial
namespace GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries
variable {R : Type} [CommRing R]
end GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries
end


