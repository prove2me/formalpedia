-- Prove2me | Definitions.hex_bf.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:39:41.932484+00:00
-- url     : https://prove2.me/theorems/bfa19270-2f52-5a64-930d-8e958b04c202
-- title:
--   Local Rank One Volume Bound
-- statement:
--   Definitions and structural lemmas for Local Rank One Volume Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalRankOneVolumeBound.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_49.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolumeStatement
import Definitions.hex_37.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceGramUnitScalingStatement
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_5c.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_DiagonalPhaseFirstVector
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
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
namespace GlobalTheory.CompanionTheory.WeilSiegel.DilPush
end GlobalTheory.CompanionTheory.WeilSiegel.DilPush


