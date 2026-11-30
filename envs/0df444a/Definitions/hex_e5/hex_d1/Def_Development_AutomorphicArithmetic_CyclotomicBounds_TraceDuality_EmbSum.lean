-- Prove2me | Definitions.hex_e5.hex_d1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_EmbSum
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_EmbSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:15.937242+00:00
-- url     : https://prove2.me/theorems/e5d1708f-5ede-49e8-bf53-37fb85202295
-- title:
--   Emb Sum
-- statement:
--   Definitions and structural lemmas for Emb Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/EmbSum.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct NNReal
open Classical


