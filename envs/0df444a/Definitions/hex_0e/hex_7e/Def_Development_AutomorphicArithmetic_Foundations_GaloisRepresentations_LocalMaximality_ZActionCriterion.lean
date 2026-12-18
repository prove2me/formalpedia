-- Prove2me | Definitions.hex_0e.hex_7e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ZActionCriterion
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ZActionCriterion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:41:55.614186+00:00
-- url     : https://prove2.me/theorems/0e7e9e90-b4ae-51b8-bea0-bc3bf975ee00
-- title:
--   ZAction Criterion
-- statement:
--   Definitions and structural lemmas for ZAction Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ZActionCriterion.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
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


