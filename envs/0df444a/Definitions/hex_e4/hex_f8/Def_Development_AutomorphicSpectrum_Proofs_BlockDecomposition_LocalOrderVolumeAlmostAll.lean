-- Prove2me | Definitions.hex_e4.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAll
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:15:36.82118+00:00
-- url     : https://prove2.me/theorems/e4f83fe6-f6c5-5b56-8134-cd6ae3537f1b
-- title:
--   Local Order Volume Almost All
-- statement:
--   Definitions and structural lemmas for Local Order Volume Almost All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderVolumeAlmostAll.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Definitions.hex_91.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolume
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit


