-- Prove2me | Definitions.hex_85.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicRankOneGlobalVolume
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicRankOneGlobalVolume
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:57.368426+00:00
-- url     : https://prove2.me/theorems/853d63fb-ec8a-5acf-9687-81f73f7fcb66
-- title:
--   Hyperbolic Rank One Global Volume
-- statement:
--   Definitions and structural lemmas for Hyperbolic Rank One Global Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperbolicRankOneGlobalVolume.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_99.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMeasurableSetPrimV
import Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
import Definitions.hex_98.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatStabOfIntegral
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimOne


