-- Prove2me | solution 1 for GlobalTheory.T.polarization_symmetric_form_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:42:53.179255+00:00
-- url     : https://prove2.me/submissions/57544c7b-58f0-4f7b-920f-6887fca7ad4f

import Mathlib
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSymmetricFormIdentity
import Mathlib
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationSymmetricFormIdentityStatement
import Theorems.hex_ab.hex_1a.Thm_GlobalTheory_linear_coeff_compare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V J : Type} [AddCommGroup V] [Module ℝ V] (e : ℕ) (Ψ : MvPolynomial J ℝ →ₗ[ℝ] ℝ) (x ℓ : MvPolynomial J ℝ) (num : MultilinearMap ℝ (fun _ : Fin (e + 1) => V) ℝ), (∀ (v : Fin (e + 1) → V) (ρ : Equiv.Perm (Fin (e + 1))), num (v ∘ ρ) = num v) → ∀ (ν : ℝ) (w a : V), (∀ t : ℤ, Ψ ((MvPolynomial.C (t : ℝ) * x + ℓ) ^ (e + 1)) = ν * num (fun _ => w + (t : ℝ) • a)) → Ψ (x * ℓ ^ e) = ν * num (Fin.cons a fun _ => w) := by
  first | exact @GlobalTheory.linear_coeff_compare | exact GlobalTheory.linear_coeff_compare | (intros; apply GlobalTheory.linear_coeff_compare <;> assumption)
end _root_.GlobalTheory.T
