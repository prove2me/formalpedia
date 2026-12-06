-- Prove2me | Definitions.hex_2d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureExtensionByScalar
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureExtensionByScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:14.273556+00:00
-- url     : https://prove2.me/theorems/2d11d0c1-0e56-5065-9e22-865b7b849f48
-- title:
--   Theta Measure Extension By Scalar
-- statement:
--   Definitions and structural lemmas for Theta Measure Extension By Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaMeasureExtensionByScalar.lean

import Mathlib
import Definitions.hex_95.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableEmbeddingOfInjectiveProperStatement
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory.CompanionTheory.SW.ThetaStage
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta
section Tuples
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Tuples
end GlobalTheory.CompanionTheory.WeilSiegel.Free.FrameTheta


