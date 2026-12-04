-- Prove2me | Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:43:37.157383+00:00
-- url     : https://prove2.me/theorems/ce6f216e-7294-547a-a6c2-f52d3b0ae826
-- title:
--   Fibre Volume Compact Bound
-- statement:
--   Definitions and structural lemmas for Fibre Volume Compact Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreVolumeCompactBound.lean

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_97.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreMeasureUnramified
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
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.FibreBound
end GlobalTheory.CompanionTheory.WeilSiegel.Free.FibreBound


