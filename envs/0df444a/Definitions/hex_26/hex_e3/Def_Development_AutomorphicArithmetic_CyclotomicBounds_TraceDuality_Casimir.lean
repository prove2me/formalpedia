-- Prove2me | Definitions.hex_26.hex_e3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_Casimir
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:48.349041+00:00
-- url     : https://prove2.me/theorems/26e36ec4-6d89-43cb-a69e-d502566ff9c5
-- title:
--   Casimir
-- statement:
--   Definitions and structural lemmas for Casimir, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/Casimir.lean

import Mathlib
import Definitions.hex_d0.hex_30.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_TraceForm
import Definitions.hex_2c.hex_88.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_DualFamily
import Definitions.hex_e5.hex_d1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_EmbSum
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


