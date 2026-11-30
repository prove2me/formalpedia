-- Prove2me | Definitions.hex_59.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneVectorFormulaOfParts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneVectorFormulaOfParts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:17:48.942242+00:00
-- url     : https://prove2.me/theorems/59157c96-4be0-55fe-abe7-492e5b467b7b
-- title:
--   One Vector Formula Of Parts
-- statement:
--   Definitions and structural lemmas for One Vector Formula Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneVectorFormulaOfParts.lean

import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_15.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open PositivityTheory.Rg.Mass
namespace GlobalTheory.CompanionTheory.Mass
end GlobalTheory.CompanionTheory.Mass


