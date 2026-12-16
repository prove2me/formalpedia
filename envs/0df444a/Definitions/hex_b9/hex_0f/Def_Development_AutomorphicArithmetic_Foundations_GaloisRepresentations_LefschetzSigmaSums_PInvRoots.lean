-- Prove2me | Definitions.hex_b9.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PInvRoots
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PInvRoots
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:07:36.424656+00:00
-- url     : https://prove2.me/theorems/b90f2384-e39d-5e3d-bf5b-1c7d5f15f83f
-- title:
--   PInv Roots
-- statement:
--   Definitions and structural lemmas for PInv Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PInvRoots.lean

import Mathlib
import Definitions.hex_6d.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.LocalSmoothExtension


