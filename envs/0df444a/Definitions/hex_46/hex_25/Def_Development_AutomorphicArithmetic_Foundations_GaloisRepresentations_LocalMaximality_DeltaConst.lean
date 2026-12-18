-- Prove2me | Definitions.hex_46.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeltaConst
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeltaConst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:46:44.504491+00:00
-- url     : https://prove2.me/theorems/46259b5a-2a79-58d7-8660-394664ee3cc9
-- title:
--   Delta Const
-- statement:
--   Definitions and structural lemmas for Delta Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeltaConst.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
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
set_option autoImplicit false
namespace UpperTheory.Gal.productCup_of_system
section
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K'] {d : ℕ}
  (x : Fin (d + 1) → Fˣ) (j2 : K →ₐ[ℂ] K')
end
end UpperTheory.Gal.productCup_of_system


