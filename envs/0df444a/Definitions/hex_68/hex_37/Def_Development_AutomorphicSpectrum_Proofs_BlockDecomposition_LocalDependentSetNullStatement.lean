-- Prove2me | Definitions.hex_68.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNullStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNullStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:53:15.92953+00:00
-- url     : https://prove2.me/theorems/6837ec84-fb02-546b-91ea-0daade71337e
-- title:
--   Local Dependent Set Null Statement
-- statement:
--   Definitions and structural lemmas for Local Dependent Set Null Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDependentSetNullStatement.lean

import Mathlib
import Definitions.hex_e2.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDependentSetNull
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


