-- Prove2me | solution 1 for GlobalTheory.T.card_mul_finrank_characterSpace_of_free_permuted_summands
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:39:43.308366+00:00
-- url     : https://prove2.me/submissions/cb036f81-982c-4a84-9400-6b4e427aa4e0

import Mathlib
import Definitions.hex_41.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMulFinrankCharacterSpaceOfFreePermutedSumman
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMulFinrankCharacterSpaceOfFreePermutedSummanStatement
import Theorems.hex_02.hex_46.Thm_GlobalTheory_BadCount_card_mul_finrank_eig_of_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K Γ V X : Type) [Field K] [CharZero K] [Group Γ] [Finite Γ] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype X] [DecidableEq X] (ρ : Representation K Γ V) (H : Subgroup Γ) [MulAction H X], (∀ (h : H) (x : X), h • x = x → h = 1) → ∀ (A : X → Submodule K V), DirectSum.IsInternal A → (∀ (h : H) (x : X), ∀ v ∈ A x, ρ h v ∈ A (h • x)) → ∀ (Hb : Subgroup Γ), Hb ≤ H → ∀ lam : Hb →* Kˣ, Nat.card Hb * finrank K (eig ρ Hb lam) = finrank K V := by
  first | exact @GlobalTheory.BadCount.card_mul_finrank_eig_of_free | exact GlobalTheory.BadCount.card_mul_finrank_eig_of_free | (intros; apply GlobalTheory.BadCount.card_mul_finrank_eig_of_free <;> assumption)
end _root_.GlobalTheory.T
