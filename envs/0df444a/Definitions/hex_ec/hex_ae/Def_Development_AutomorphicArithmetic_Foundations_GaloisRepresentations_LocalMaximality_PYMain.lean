-- Prove2me | Definitions.hex_ec.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYMain
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PYMain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:00:25.841483+00:00
-- url     : https://prove2.me/theorems/ecaec715-80e1-5e32-863b-a7371c0961f6
-- title:
--   PYMain
-- statement:
--   Definitions and structural lemmas for PYMain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PYMain.lean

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
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 GlobalTheory.W1.Lef UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
set_option autoImplicit false
namespace UpperTheory.Gal.productCup_of_system
section
variable {F L : Type} [Field F] [Field L] [Algebra ℂ F] [Algebra ℂ L] [Algebra F L] [IsScalarTower ℂ F L] {d : ℕ}
end
section
variable {β κ₁ κ₂ : Type} [LinearOrder β] [LinearOrder κ₁] [LinearOrder κ₂]
end
section
variable {F K : Type} [Field F] [Field K] [Algebra ℂ F] [Algebra ℂ K] [Algebra F K] [IsScalarTower ℂ F K] {d : ℕ}
  (x : Fin (d + 1) → Fˣ)
end
end UpperTheory.Gal.productCup_of_system


