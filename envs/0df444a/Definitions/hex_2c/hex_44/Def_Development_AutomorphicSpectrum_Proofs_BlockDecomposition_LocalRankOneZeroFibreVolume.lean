-- Prove2me | Definitions.hex_2c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolume
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolume
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:25.554398+00:00
-- url     : https://prove2.me/theorems/2c440aa7-ae05-56a5-a76c-e92e70d4f404
-- title:
--   Local Rank One Zero Fibre Volume
-- statement:
--   Definitions and structural lemmas for Local Rank One Zero Fibre Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalRankOneZeroFibreVolume.lean

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ScaleFib
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.ScaleFib


