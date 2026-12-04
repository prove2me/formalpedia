-- Prove2me | Definitions.hex_6d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanScaling
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanScaling
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:57:20.685157+00:00
-- url     : https://prove2.me/theorems/6dfa974d-e29c-59e5-a84e-60cb9c76a2e4
-- title:
--   Archimedean Scaling
-- statement:
--   Definitions and structural lemmas for Archimedean Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanScaling.lean

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_f8.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousScale
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW.HaarScale
end GlobalTheory.CompanionTheory.SW.HaarScale


