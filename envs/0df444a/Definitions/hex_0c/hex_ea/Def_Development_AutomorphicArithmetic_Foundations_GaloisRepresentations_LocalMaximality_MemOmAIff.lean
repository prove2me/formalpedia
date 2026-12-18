-- Prove2me | Definitions.hex_0c.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemOmAIff
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MemOmAIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:42:40.153951+00:00
-- url     : https://prove2.me/theorems/0cea4708-a529-5899-8dc4-581a0a1ba848
-- title:
--   Mem Om AIff
-- statement:
--   Definitions and structural lemmas for Mem Om AIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/MemOmAIff.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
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
variable {F : Type} [Field F] [Algebra ℂ F] {d : ℕ} (x : Fin (d + 1) → Fˣ)
end


