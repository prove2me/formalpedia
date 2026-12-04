-- Prove2me | Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocalStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocalStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:55:51.722609+00:00
-- url     : https://prove2.me/theorems/bd8fabcd-3810-5de6-8b11-d4db37bfbec9
-- title:
--   Rank One Free Fibre Local Statement
-- statement:
--   Definitions and structural lemmas for Rank One Free Fibre Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneFreeFibreLocalStatement.lean

import Mathlib
import Definitions.hex_17.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFreeFibreLocal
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


