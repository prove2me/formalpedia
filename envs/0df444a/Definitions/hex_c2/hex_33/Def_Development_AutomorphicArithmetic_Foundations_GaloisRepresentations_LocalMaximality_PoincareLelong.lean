-- Prove2me | Definitions.hex_c2.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PoincareLelong
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PoincareLelong
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:19:59.172778+00:00
-- url     : https://prove2.me/theorems/c2330990-909d-58a8-b03f-a927b8aaa1d1
-- title:
--   Poincare Lelong
-- statement:
--   Definitions and structural lemmas for Poincare Lelong, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PoincareLelong.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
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


