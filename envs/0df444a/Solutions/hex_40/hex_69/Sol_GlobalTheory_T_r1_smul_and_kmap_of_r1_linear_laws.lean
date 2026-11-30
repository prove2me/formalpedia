-- Prove2me | solution 1 for GlobalTheory.T.r1_smul_and_kmap_of_r1_linear_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:30.041007+00:00
-- url     : https://prove2.me/submissions/d8591250-59ba-4dc5-bcad-d56509406fd6

import Mathlib
import Definitions.hex_16.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerPotentialIncrementLinearLaws
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_21.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerPotentialIncrementLinearLawsStatement
import Theorems.hex_33.hex_04.Thm_GlobalTheory_KZ_H3_isKummerPotentialIncrement_linear_laws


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
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], (∀ (x x' : X.Khat l) (h h' : ℂ → ℤ_[l]), R1 X l x h → R1 X l x' h' → R1 X l (x + x') (h + h')) ∧ R1 X l 0 0 ∧ (∀ (c : ℤ_[l]) (x : X.Khat l) (h : ℂ → ℤ_[l]), R1 X l x h → R1 X l (c • x) (c • h)) ∧ (∀ (m : Matrix (Fin 2) (Fin 2) ℤ) (x : X.Khat l) (h : ℂ → ℤ_[l]), 0 < m.det → R1 X l x h → R1 X l (X.kmap l (X.sl (toGQ m)).toRingEquiv x) (fun z => h (mob (toGQ m) z))) := by
  first | exact @GlobalTheory.KZ.H3.isKummerPotentialIncrement_linear_laws | exact GlobalTheory.KZ.H3.isKummerPotentialIncrement_linear_laws | (intros; apply GlobalTheory.KZ.H3.isKummerPotentialIncrement_linear_laws <;> assumption)
end _root_.GlobalTheory.T
