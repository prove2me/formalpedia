-- Prove2me | Definitions.hex_af.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:44.550418+00:00
-- url     : https://prove2.me/theorems/af065ba4-a71f-5117-b491-b79b2153f6d1
-- title:
--   Local Rank One Volume Bound Statement
-- statement:
--   Definitions and structural lemmas for Local Rank One Volume Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalRankOneVolumeBoundStatement.lean

import Mathlib
import Definitions.hex_bf.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneVolumeBound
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


