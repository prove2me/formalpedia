-- Prove2me | solution 1 for GlobalTheory.T.siegel_function_transformation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:32:48.019864+00:00
-- url     : https://prove2.me/submissions/fe776b8b-fb64-4202-b97a-ca2e072f0221

import Mathlib
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformation
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionTransformationStatement
import Theorems.hex_6b.hex_55.Thm_GlobalTheory_Sieg_sg_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (c : ℕ) (x : Fin 2 → ℚ) (γ : SL(2, ℤ)) (τ : ℍ), admitted c x → sg c x (γ • τ) = sg c (act x γ) τ := by
  first | exact @GlobalTheory.Sieg.sg_smul | exact GlobalTheory.Sieg.sg_smul | (intros; apply GlobalTheory.Sieg.sg_smul <;> assumption)
end _root_.GlobalTheory.T
