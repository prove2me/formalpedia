-- Prove2me | Definitions.hex_41.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RatioMemRB
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RatioMemRB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:45:43.972489+00:00
-- url     : https://prove2.me/theorems/41fb8d76-8970-5b0f-bb48-a1e869bf7daa
-- title:
--   Ratio Mem RB
-- statement:
--   Definitions and structural lemmas for Ratio Mem RB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RatioMemRB.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_06.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraStandardOpenIffPowSmulStatement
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


