-- Prove2me | Definitions.hex_a0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneProductStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:22:08.804487+00:00
-- url     : https://prove2.me/theorems/a0ece5b8-1b58-58ca-871c-71ac9b3f09c0
-- title:
--   Finite Volume Rank One Product Statement
-- statement:
--   Definitions and structural lemmas for Finite Volume Rank One Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteVolumeRankOneProductStatement.lean

import Mathlib
import Definitions.hex_16.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteVolumeRankOneProduct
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


