-- Prove2me | Definitions.hex_f2.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IdJCriterion
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_IdJCriterion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:43:26.987628+00:00
-- url     : https://prove2.me/theorems/f2f73f0a-a797-58b0-80aa-c86af6c51580
-- title:
--   Id JCriterion
-- statement:
--   Definitions and structural lemmas for Id JCriterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/IdJCriterion.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement
import Definitions.hex_0e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosureProperties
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


