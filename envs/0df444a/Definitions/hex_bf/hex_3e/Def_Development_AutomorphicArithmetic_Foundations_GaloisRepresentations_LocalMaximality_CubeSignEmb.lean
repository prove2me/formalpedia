-- Prove2me | Definitions.hex_bf.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeSignEmb
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeSignEmb
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:21:40.22971+00:00
-- url     : https://prove2.me/theorems/bf3e7c4d-fbd5-5534-a3c3-159266fa2442
-- title:
--   Cube Sign Emb
-- statement:
--   Definitions and structural lemmas for Cube Sign Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CubeSignEmb.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_49.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CubeSignEmb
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


