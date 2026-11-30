-- Prove2me | solution 1 for Nikodym.LowerBound.leadingExponents_add_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:47.250721+00:00
-- url     : https://prove2.me/submissions/28404305-60f3-48e7-83bb-97e25a5bd7bb

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution {α : Fin d →₀ ℕ} (hα : α ∈ leadingExponents I)
    (γ : Fin d →₀ ℕ) : α + γ ∈ leadingExponents I := by
  classical
  obtain ⟨f, hf, hf0, rfl⟩ := hα
  have hm : (monomial γ (1 : K) : MvPolynomial (Fin d) K) ≠ 0 := by
    rw [Ne, monomial_eq_zero]
    exact one_ne_zero
  refine ⟨monomial γ 1 * f, I.mul_mem_left _ hf, mul_ne_zero hm hf0, ?_⟩
  rw [degree_mul hm hf0, degree_monomial, if_neg one_ne_zero, add_comm]
end Nikodym.LowerBound
