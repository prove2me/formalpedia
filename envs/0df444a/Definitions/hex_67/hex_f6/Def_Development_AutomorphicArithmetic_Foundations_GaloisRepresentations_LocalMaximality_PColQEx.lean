-- Prove2me | Definitions.hex_67.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PColQEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PColQEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:21:37.925768+00:00
-- url     : https://prove2.me/theorems/67f660fb-d156-5006-afe4-b74926919e19
-- title:
--   PCol QEx
-- statement:
--   Definitions and structural lemmas for PCol QEx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PColQEx.lean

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


