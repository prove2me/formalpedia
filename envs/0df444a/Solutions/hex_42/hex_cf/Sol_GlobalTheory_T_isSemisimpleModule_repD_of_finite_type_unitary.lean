-- Prove2me | solution 1 for GlobalTheory.T.isSemisimpleModule_repD_of_finite_type_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:33.458333+00:00
-- url     : https://prove2.me/submissions/e1f13939-d52c-47b3-8e33-9cb276825c54

import Mathlib
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_f8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficientsStatement
import Theorems.hex_b3.hex_e6.Thm_GlobalTheory_LocFinIso_isSemisimpleModule_repD_of_locally_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K), (∀ k ∈ K, k⁻¹ ∈ K) → ∀ (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D), (∀ x ∈ D, ∃ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), LinearIndependent ℂ b ∧ (∀ i, b i ∈ D) ∧ x ∈ Submodule.span ℂ (Set.range b) ∧ (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) ∧ (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ)) → IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule := by
  first | exact @GlobalTheory.LocFinIso.isSemisimpleModule_repD_of_locally_unitary | exact GlobalTheory.LocFinIso.isSemisimpleModule_repD_of_locally_unitary | (intros; apply GlobalTheory.LocFinIso.isSemisimpleModule_repD_of_locally_unitary <;> assumption)
end _root_.GlobalTheory.T
