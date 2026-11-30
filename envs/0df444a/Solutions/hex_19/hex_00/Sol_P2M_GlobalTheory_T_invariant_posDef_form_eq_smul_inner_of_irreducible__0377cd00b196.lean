-- Prove2me | solution 1 for P2M_GlobalTheory_T_invariant_posDef_form_eq_smul_inner_of_irreducible__0377cd00b196
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:12.636869+00:00
-- url     : https://prove2.me/submissions/01b34ab0-4a85-4477-bb8e-337f2cfbd0c9

import Mathlib
import Definitions.hex_d6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
import Theorems.hex_d9.hex_79.Thm_GlobalTheory_invariant_posDef_form_eq_smul_inner_of_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (I : Type) (π : I → (W →L[ℂ] W)) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), (∀ i v, ‖π i v‖ = ‖v‖) → (∀ S : Submodule ℂ W, (∀ i, ∀ v ∈ S, π i v ∈ S) → S = ⊥ ∨ S = ⊤) → (∀ i x y, B (π i x) (π i y) = B x y) → (∀ x y, B y x = star (B x y)) → (∀ x, x ≠ 0 → 0 < (B x x).re) → ∃ c : ℝ, 0 < c ∧ (Nontrivial W → ∀ x y, B x y = c * ⟪x, y⟫_ℂ) := by
  first | exact @GlobalTheory.invariant_posDef_form_eq_smul_inner_of_irreducible | exact GlobalTheory.invariant_posDef_form_eq_smul_inner_of_irreducible | (intros; apply GlobalTheory.invariant_posDef_form_eq_smul_inner_of_irreducible <;> assumption)
end _root_.GlobalTheory.T
