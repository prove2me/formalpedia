-- Prove2me | solution 1 for GlobalTheory.T.kummerRelatedPair_fst_eq_zero_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:20.430381+00:00
-- url     : https://prove2.me/submissions/762db975-5175-44da-b9b7-b28f22c71acf

import Mathlib
import Definitions.hex_6e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRelatedPairFstEqZeroOfTrivial
import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_e0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRelatedPairFstEqZeroOfTrivialStatement
import Theorems.hex_c2.hex_6a.Thm_GlobalTheory_KZ_H3_LamInj_fst_eq_zero_of_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l w : ℕ) [Fact l.Prime], 1 ≤ N → ∀ {E : Type} [Field E] [Algebra ℤ_[l] E], CharZero E → ∀ (y : E ⊗[ℤ_[l]] X.Fn l) (G : ℂ → MvPolynomial (Fin 2) E), (y, G) ∈ H3.abelian₂ X l E → G ∈ Triv E w (Gam N l) → y = 0 := by
  first | exact @GlobalTheory.KZ.H3.LamInj.fst_eq_zero_of_triv | exact GlobalTheory.KZ.H3.LamInj.fst_eq_zero_of_triv | (intros; apply GlobalTheory.KZ.H3.LamInj.fst_eq_zero_of_triv <;> assumption)
end _root_.GlobalTheory.T
