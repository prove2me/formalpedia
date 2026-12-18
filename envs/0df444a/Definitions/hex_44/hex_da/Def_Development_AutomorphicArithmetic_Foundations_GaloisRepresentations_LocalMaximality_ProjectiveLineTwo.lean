-- Prove2me | Definitions.hex_44.hex_da.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProjectiveLineTwo
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProjectiveLineTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:19:36.10927+00:00
-- url     : https://prove2.me/theorems/44da24ca-aab6-52b6-83bf-9de166ac5b23
-- title:
--   Projective Line Two
-- statement:
--   Definitions and structural lemmas for Projective Line Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ProjectiveLineTwo.lean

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
namespace UpperTheory.Gal.productCup_of_system.ProjectiveLineTwo
variable {E : Type} [AddCommGroup E] [Module ℂ E]
end UpperTheory.Gal.productCup_of_system.ProjectiveLineTwo


