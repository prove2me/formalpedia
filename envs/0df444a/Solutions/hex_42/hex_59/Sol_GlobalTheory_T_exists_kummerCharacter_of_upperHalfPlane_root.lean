-- Prove2me | solution 1 for GlobalTheory.T.exists_kummerCharacter_of_upperHalfPlane_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:11:09.321197+00:00
-- url     : https://prove2.me/submissions/f7fcdf27-616e-4c60-b1bc-cbc772c624c1

import Mathlib
import Definitions.hex_b2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterOfUpperHalfPlaneRoot
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterOfUpperHalfPlaneRootStatement
import Theorems.hex_81.hex_c7.Thm_GlobalTheory_KZ_H3_kum_of_isRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (x : X.Khat l) (f : X.Kˣ) (a b : ℂ → ℂ), AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n f → IsRoot X (l ^ n) f a b → ∃ χ : SL(2, ℤ) → ZMod (l ^ n), Kum X l n x χ := by
  first | exact @GlobalTheory.KZ.H3.kum_of_isRoot | exact GlobalTheory.KZ.H3.kum_of_isRoot | (intros; apply GlobalTheory.KZ.H3.kum_of_isRoot <;> assumption)
end _root_.GlobalTheory.T
