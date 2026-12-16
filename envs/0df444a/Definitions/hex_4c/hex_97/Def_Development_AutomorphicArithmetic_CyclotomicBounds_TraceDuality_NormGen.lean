-- Prove2me | Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_NormGen
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_NormGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:08.950497+00:00
-- url     : https://prove2.me/theorems/4c970e18-d2bf-56dc-8ea5-276fe9d3b41f
-- title:
--   Norm Gen
-- statement:
--   Definitions and structural lemmas for Norm Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/TraceDuality/NormGen.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_60.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_TraceDuality_ValGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped NNReal


