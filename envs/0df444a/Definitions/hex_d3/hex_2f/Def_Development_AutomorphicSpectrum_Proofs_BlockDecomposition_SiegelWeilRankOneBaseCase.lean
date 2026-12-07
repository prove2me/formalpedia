-- Prove2me | Definitions.hex_d3.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilRankOneBaseCase
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilRankOneBaseCase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:29.282422+00:00
-- url     : https://prove2.me/theorems/d32f5acb-a55b-5e84-9bbd-52e362d995e5
-- title:
--   Siegel Weil Rank One Base Case
-- statement:
--   Definitions and structural lemmas for Siegel Weil Rank One Base Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilRankOneBaseCase.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
namespace GlobalTheory.CompanionTheory.Base1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CompanionTheory.Base1


