-- Prove2me | Definitions.hex_4b.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_POmLoc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_POmLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:47:50.474481+00:00
-- url     : https://prove2.me/theorems/4b3018a2-aaf8-5e8a-8c2e-3d66c95e7b4d
-- title:
--   POm Loc
-- statement:
--   Definitions and structural lemmas for POm Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/POmLoc.lean

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
section OmLocAux
variable {L : Type} [Field L] [Algebra ℂ L]
noncomputable def om1 (B : Subalgebra ℂ L) : Submodule ℂ Ω[L⁄ℂ] :=
  Submodule.span ℂ {w | ∃ b ∈ B, ∃ u ∈ B, w = b • D ℂ L u}
end OmLocAux


