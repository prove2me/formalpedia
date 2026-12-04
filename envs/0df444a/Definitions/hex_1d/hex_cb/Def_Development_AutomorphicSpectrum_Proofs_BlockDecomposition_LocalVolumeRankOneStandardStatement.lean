-- Prove2me | Definitions.hex_1d.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandardStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandardStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:03:09.259486+00:00
-- url     : https://prove2.me/theorems/1dcb912a-5600-5516-9fbd-df8c9dbe86ad
-- title:
--   Local Volume Rank One Standard Statement
-- statement:
--   Definitions and structural lemmas for Local Volume Rank One Standard Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalVolumeRankOneStandardStatement.lean

import Mathlib
import Definitions.hex_7e.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeRankOneStandard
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


