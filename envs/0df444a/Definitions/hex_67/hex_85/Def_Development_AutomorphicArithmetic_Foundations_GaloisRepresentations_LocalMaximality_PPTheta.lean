-- Prove2me | Definitions.hex_67.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPTheta
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PPTheta
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:38:30.481634+00:00
-- url     : https://prove2.me/theorems/67855e99-5ebb-5d54-b55f-1e7379dcb713
-- title:
--   PPTheta
-- statement:
--   Definitions and structural lemmas for PPTheta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PPTheta.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_1e.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PWdUni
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
variable {F : Type} (K : Type) [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K]
  {d : ℕ} (x : Fin (d + 1) → Fˣ) (a : ℕ)
end


