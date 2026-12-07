-- Prove2me | Definitions.hex_53.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:41.771832+00:00
-- url     : https://prove2.me/theorems/536ecd91-59e4-5807-932c-7c4f18d93111
-- title:
--   Infinite Adele Haar Scaling Totally Real
-- statement:
--   Definitions and structural lemmas for Infinite Adele Haar Scaling Totally Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteAdeleHaarScalingTotallyReal.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.HaarUnit
section Borel
attribute [local instance 100000] GroundTheory.Global.measurableSpace_infiniteAdeleRing
end Borel
end GlobalTheory.CompanionTheory.SW.HaarUnit
end


