-- Prove2me | Definitions.hex_7e.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandard
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandard
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:30.036338+00:00
-- url     : https://prove2.me/theorems/7e351355-e401-54c2-b85e-92f9c467d586
-- title:
--   Local Volume Rank One Standard
-- statement:
--   Definitions and structural lemmas for Local Volume Rank One Standard, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeRankOneStandard.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.ScaleZero
end GlobalTheory.CompanionTheory.WeilSiegel.Free.ScaleZero


