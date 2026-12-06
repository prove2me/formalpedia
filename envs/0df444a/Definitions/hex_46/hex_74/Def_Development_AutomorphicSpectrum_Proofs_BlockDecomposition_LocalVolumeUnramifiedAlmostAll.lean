-- Prove2me | Definitions.hex_46.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeUnramifiedAlmostAll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeUnramifiedAlmostAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:51.282804+00:00
-- url     : https://prove2.me/theorems/4674a7b4-8776-521b-afa4-d2cf55d5d81d
-- title:
--   Local Volume Unramified Almost All
-- statement:
--   Definitions and structural lemmas for Local Volume Unramified Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeUnramifiedAlmostAll.lean

import Mathlib
import Definitions.hex_74.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibrationDisintegrationStatement
import Definitions.hex_95.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableEmbeddingOfInjectiveProperStatement
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_0f.hex_98.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalMeasuresOrthogonalSumAlmostAllPlaces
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
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.StageGoodFree
end GlobalTheory.CompanionTheory.SW.StageGoodFree


