-- Prove2me | Definitions.hex_17.hex_f3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexExtensionCountable
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexExtensionCountable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:07.147992+00:00
-- url     : https://prove2.me/theorems/17f3e1ac-fc12-4304-a0d8-8066270af859
-- title:
--   Exists Complex Extension Countable
-- statement:
--   Definitions and structural lemmas for Exists Complex Extension Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsComplexExtensionCountable.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical


