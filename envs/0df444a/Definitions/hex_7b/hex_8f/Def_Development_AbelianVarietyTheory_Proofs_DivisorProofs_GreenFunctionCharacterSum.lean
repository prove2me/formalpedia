-- Prove2me | Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenFunctionCharacterSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenFunctionCharacterSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:39.918783+00:00
-- url     : https://prove2.me/theorems/7b8f36ad-e9b0-45d5-b733-89af34f63474
-- title:
--   Green Function Character Sum
-- statement:
--   Definitions and structural lemmas for Green Function Character Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenFunctionCharacterSum.lean

import Mathlib
import Definitions.hex_92.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonResolutionPotentialComparison
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical


