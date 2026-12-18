-- Prove2me | Definitions.hex_f4.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FixZOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FixZOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:50:58.879528+00:00
-- url     : https://prove2.me/theorems/f42b4d9f-5275-5a38-b681-dab03d8bc6c6
-- title:
--   Fix ZOf
-- statement:
--   Definitions and structural lemmas for Fix ZOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FixZOf.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


