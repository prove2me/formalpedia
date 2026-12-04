-- Prove2me | Definitions.hex_a1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAllStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAllStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:06:22.900014+00:00
-- url     : https://prove2.me/theorems/a1e88e16-d0f4-5323-a451-1b4c3b3b2b6a
-- title:
--   Local Order Two Primes Almost All Statement
-- statement:
--   Definitions and structural lemmas for Local Order Two Primes Almost All Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAllStatement.lean

import Mathlib
import Definitions.hex_44.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAll
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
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


