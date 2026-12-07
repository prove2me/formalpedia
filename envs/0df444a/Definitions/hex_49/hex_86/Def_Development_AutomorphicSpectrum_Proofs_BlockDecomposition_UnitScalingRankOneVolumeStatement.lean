-- Prove2me | Definitions.hex_49.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolumeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolumeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:30.354493+00:00
-- url     : https://prove2.me/theorems/49863877-3400-57ef-985f-44969454fbc7
-- title:
--   Unit Scaling Rank One Volume Statement
-- statement:
--   Definitions and structural lemmas for Unit Scaling Rank One Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitScalingRankOneVolumeStatement.lean

import Mathlib
import Definitions.hex_91.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolume
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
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


