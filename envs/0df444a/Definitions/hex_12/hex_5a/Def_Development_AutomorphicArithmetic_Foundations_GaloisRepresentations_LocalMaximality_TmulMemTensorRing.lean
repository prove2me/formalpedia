-- Prove2me | Definitions.hex_12.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TmulMemTensorRing
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TmulMemTensorRing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:43:14.471483+00:00
-- url     : https://prove2.me/theorems/125a4fcb-9081-58d0-8be9-be51b0730819
-- title:
--   Tmul Mem Tensor Ring
-- statement:
--   Definitions and structural lemmas for Tmul Mem Tensor Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TmulMemTensorRing.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
noncomputable section
namespace UpperTheory.Gal.productCup_of_system
section
variable {F : Type} [Field F] [Algebra ℂ F] {d : ℕ} (x : Fin (d + 1) → Fˣ)
abbrev PP (I J : Finset (Fin (d + 1))) (j : Fin (d + 1)) : Submodule ℂ (F ⊗[ℂ] F) :=
  sm (Algebra.lmul ℂ (F ⊗[ℂ] F)) (Subalgebra.toSubmodule (R0 x I J)) (Set.range (f0 x j))
end
end UpperTheory.Gal.productCup_of_system
end


