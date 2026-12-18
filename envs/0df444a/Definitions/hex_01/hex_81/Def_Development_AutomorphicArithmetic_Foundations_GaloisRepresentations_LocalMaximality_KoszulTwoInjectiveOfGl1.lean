-- Prove2me | Definitions.hex_01.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoInjectiveOfGl1
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_KoszulTwoInjectiveOfGl1
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:22:29.323959+00:00
-- url     : https://prove2.me/theorems/0181727d-e74c-558a-a9fd-96923a386101
-- title:
--   Koszul Two Injective Of Gl1
-- statement:
--   Definitions and structural lemmas for Koszul Two Injective Of Gl1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/KoszulTwoInjectiveOfGl1.lean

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


