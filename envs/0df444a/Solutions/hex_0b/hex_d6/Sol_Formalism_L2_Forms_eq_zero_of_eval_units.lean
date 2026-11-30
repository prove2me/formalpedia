-- Prove2me | solution 1 for Formalism.L2.Forms.eq_zero_of_eval_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:58:06.058372+00:00
-- url     : https://prove2.me/submissions/2eb02a9c-0374-4109-b6b8-8f062a89b38e

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
import Theorems.hex_ce.hex_eb.Thm_Formalism_L2_Forms_eval_detAll
import Theorems.hex_0c.hex_e1.Thm_Formalism_L2_Forms_detAll_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (P : MvPolynomial (ι × Fin n × Fin n) ℂ)
    (h : ∀ x : ι × Fin n × Fin n → ℂ, (∀ τ, IsUnit (Matrix.of fun a b => x (τ, a, b)).det) → eval x P = 0) : P = 0 := by
  have h2 : P * detAll ι n = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, eval_detAll, map_zero]
    by_cases hx : ∀ τ, IsUnit (Matrix.of fun a b => x (τ, a, b)).det
    · rw [h x hx, zero_mul]
    · push_neg at hx
      obtain ⟨τ, hτ⟩ := hx
      rw [isUnit_iff_ne_zero, not_not] at hτ
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) hτ, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_right detAll_ne_zero
end Formalism.L2.Forms
