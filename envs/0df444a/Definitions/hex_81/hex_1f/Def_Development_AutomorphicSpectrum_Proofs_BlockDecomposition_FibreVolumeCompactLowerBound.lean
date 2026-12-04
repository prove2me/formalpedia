-- Prove2me | Definitions.hex_81.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactLowerBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreVolumeCompactLowerBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:43:31.579417+00:00
-- url     : https://prove2.me/theorems/811f61fd-acfb-5131-aed5-b34746a345cf
-- title:
--   Fibre Volume Compact Lower Bound
-- statement:
--   Definitions and structural lemmas for Fibre Volume Compact Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreVolumeCompactLowerBound.lean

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
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.FibreMass
end GlobalTheory.CompanionTheory.WeilSiegel.FibreMass


