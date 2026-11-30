-- Prove2me | Definitions.hex_45.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_SchurYOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:04:20.308818+00:00
-- url     : https://prove2.me/theorems/4560e04f-a6b1-40c6-a0ef-0ba5eb76bc4c
-- title:
--   Schur YOf
-- statement:
--   Definitions and structural lemmas for Schur YOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SchurDeterminants/SchurYOf.lean

import Mathlib
import Definitions.hex_90.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SchurDeterminants_PairSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial UpperTheory.Gal.Schur


