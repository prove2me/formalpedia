-- Prove2me | Definitions.hex_ec.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependentStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:31:49.017643+00:00
-- url     : https://prove2.me/theorems/ec29b9e0-5044-5edc-b8a1-aad4ffebff1e
-- title:
--   Free Cell Open Independent Statement
-- statement:
--   Definitions and structural lemmas for Free Cell Open Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependentStatement.lean

import Mathlib
import Definitions.hex_34.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependent
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage


