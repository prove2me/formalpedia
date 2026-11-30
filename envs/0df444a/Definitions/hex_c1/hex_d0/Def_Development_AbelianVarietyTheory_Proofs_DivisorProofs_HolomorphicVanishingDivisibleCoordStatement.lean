-- Prove2me | Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoordStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:48.822712+00:00
-- url     : https://prove2.me/theorems/c1d042cc-8e07-5c06-9d58-ad12ad35c448
-- title:
--   Holomorphic Vanishing Divisible Coord Statement
-- statement:
--   Definitions and structural lemmas for Holomorphic Vanishing Divisible Coord Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoordStatement.lean

import Mathlib
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter


