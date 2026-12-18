-- Prove2me | Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PEdgeB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:55:13.327226+00:00
-- url     : https://prove2.me/theorems/a7eea1fa-e234-5fc1-8870-e82fc0578c43
-- title:
--   PEdge B
-- statement:
--   Definitions and structural lemmas for PEdge B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PEdgeB.lean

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


