-- Prove2me | Definitions.hex_61.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneEulerStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneEulerStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:26:57.929184+00:00
-- url     : https://prove2.me/theorems/61466f28-866d-5d26-8b0a-af136fe2fc2a
-- title:
--   Finite Volume Rank One Euler Statement
-- statement:
--   Definitions and structural lemmas for Finite Volume Rank One Euler Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteVolumeRankOneEulerStatement.lean

import Mathlib
import Definitions.hex_e6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneEuler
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


