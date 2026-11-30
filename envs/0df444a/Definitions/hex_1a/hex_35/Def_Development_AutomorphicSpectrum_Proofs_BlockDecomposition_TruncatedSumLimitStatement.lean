-- Prove2me | Definitions.hex_1a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedSumLimitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedSumLimitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-24T20:19:58.204799+00:00
-- url     : https://prove2.me/theorems/1a35f960-f373-4cac-8538-a7d8e301267b
-- title:
--   Truncated Sum Limit Statement
-- statement:
--   Definitions and structural lemmas for Truncated Sum Limit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TruncatedSumLimitStatement.lean

import Mathlib
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedSumLimit
import Definitions.hex_01.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumNeZeroEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.Mass.MeanV PositivityTheory.Rg.Mass NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped ENNReal NNReal Classical


