-- Prove2me | Definitions.hex_b7.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAllStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAllStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:39:27.868149+00:00
-- url     : https://prove2.me/theorems/b75c8a11-3a98-5aee-8a85-cd5bcdb818ea
-- title:
--   Local Order Volume Almost All Statement
-- statement:
--   Definitions and structural lemmas for Local Order Volume Almost All Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderVolumeAlmostAllStatement.lean

import Mathlib
import Definitions.hex_e4.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAll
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


