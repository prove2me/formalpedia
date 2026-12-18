-- Prove2me | Definitions.hex_76.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WeightInverseContinuity
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WeightInverseContinuity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:26:17.751758+00:00
-- url     : https://prove2.me/theorems/76ff02f8-1d20-545d-9af4-9a4bb4ca3b9c
-- title:
--   Weight Inverse Continuity
-- statement:
--   Definitions and structural lemmas for Weight Inverse Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WeightInverseContinuity.lean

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


