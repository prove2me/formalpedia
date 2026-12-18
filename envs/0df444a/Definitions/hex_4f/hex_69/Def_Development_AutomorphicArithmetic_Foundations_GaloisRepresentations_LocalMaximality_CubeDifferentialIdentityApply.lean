-- Prove2me | Definitions.hex_4f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeDifferentialIdentityApply
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_CubeDifferentialIdentityApply
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:38:09.079482+00:00
-- url     : https://prove2.me/theorems/4f69bbcd-88e8-526e-ae42-0898adee9fe0
-- title:
--   Cube Differential Identity Apply
-- statement:
--   Definitions and structural lemmas for Cube Differential Identity Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/CubeDifferentialIdentityApply.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_64.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdBasic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
section
variable {d : ℕ} {S E : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup E] [Module ℂ E] (T : Sys d S E)
  {κ : Type} [LinearOrder κ] [Fintype κ] (n : κ → ℕ × ℕ) (z : κ → S)
end


