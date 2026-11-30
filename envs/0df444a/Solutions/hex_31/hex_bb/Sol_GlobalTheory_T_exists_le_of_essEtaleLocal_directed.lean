-- Prove2me | solution 1 for GlobalTheory.T.exists_le_of_essEtaleLocal_directed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:17.264602+00:00
-- url     : https://prove2.me/submissions/51ea119b-2e82-47af-9207-4c28a15aee9a

import Mathlib
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssEtaleLocalLeOfDirected
import Definitions.hex_d3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssEtaleLocalLeOfDirectedStatement
import Theorems.hex_a2.hex_f1.Thm_GlobalTheory_essEtaleLocal_le_of_directed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (U : Subalgebra R T) (μ : Type) [Preorder μ] [IsDirected μ (· ≤ ·)] [Nonempty μ] (V : μ → Subalgebra R T), Monotone V → (∀ x ∈ U, ∃ m, x ∈ V m) → (∀ m, ∀ x ∈ V m, ∀ y ∈ U, x * y = 1 → ∃ z ∈ V m, x * z = 1) → ∀ (W : Subalgebra R T), W ≤ U → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] W)) → ∃ m, W ≤ V m := by
  first | exact @GlobalTheory.essEtaleLocal_le_of_directed | exact GlobalTheory.essEtaleLocal_le_of_directed | (intros; apply GlobalTheory.essEtaleLocal_le_of_directed <;> assumption)
end _root_.GlobalTheory.T
