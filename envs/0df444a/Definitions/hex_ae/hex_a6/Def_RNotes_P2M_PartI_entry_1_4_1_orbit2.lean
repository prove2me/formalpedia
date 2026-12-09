-- Prove2me | Definitions.hex_ae.hex_a6.Def_RNotes_P2M_PartI_entry_1_4_1_orbit2
-- name    : RNotes_P2M_PartI_entry_1_4_1_orbit2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:11.772131+00:00
-- url     : https://prove2.me/theorems/aea6840f-5916-56a3-88fc-53359e75d2f3
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_orbit2
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_orbit2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_orbit2 of the rnote repository at 91815bf1.

import Definitions.hex_15.hex_98.Def_RNotes_P2M_PartI_entry_1_4_1_orbit
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes
open scoped Topology

/-!
# The orbit product of `Qa`

The beta factorization of Entry 1.4.1 rotates `Qa` over the orbit; this is the
`Qa` analogue of `prod_Qb_orbit`, using `Qa_eq` (factors `ζ z`, `ζ⁴ z`) and
`prod_mixed_rot` at `k = 1` and `k = 4`.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.P2M.PartI.Lemma124

/-- The product of `Qa(ζ^j x)` over the orbit is `M^2 * Qa(q)^5`, with
`q = x^5` and `M = E(q)/E(q^5)`. -/
theorem prod_Qa_orbit (x : ℂ) (hx : ‖x‖ < 1) :
    (∏ j : Fin 5, ch1QuadraticProduct (zeta^(j:ℕ) * x) alpha 1 1) =
      (RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5))^2 *
        (ch1QuadraticProduct (x^5) alpha 1 1)^5 := by
  have hx5 : ‖x^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  let A1 := RNotes.qPochhammerInfinity (x^5) ((x^5)^5)
  let A2 := RNotes.qPochhammerInfinity ((x^5)^2) ((x^5)^5)
  let A3 := RNotes.qPochhammerInfinity ((x^5)^3) ((x^5)^5)
  let A4 := RNotes.qPochhammerInfinity ((x^5)^4) ((x^5)^5)
  have hz (j : Fin 5) : ‖zeta^(j:ℕ) * x‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hzeta : ‖zeta‖ = 1 := Complex.norm_eq_one_of_pow_eq_one zeta_primitive.pow_eq_one (by norm_num)
    rw [hzeta, one_pow, one_mul]
    exact hx
  have hQ : (∏ j : Fin 5, ch1QuadraticProduct (zeta^(j:ℕ) * x) alpha 1 1) =
      ∏ j : Fin 5, (RNotes.qPochhammerInfinity (zeta * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x) *
        RNotes.qPochhammerInfinity (zeta^4 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Qa_eq _ (hz j)]
  rw [hQ, Finset.prod_mul_distrib]
  have hP1 : (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) =
      A1 * A2 * A3 * A4 * (RNotes.qPochhammerInfinity (zeta * x^5) (x^5))^5 := by
    have h := prod_mixed_rot 1 x hx
    rw [pow_one] at h
    rw [show (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x))
        = ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta * x)) (zeta^(j:ℕ) * x) by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show zeta * (zeta^(j:ℕ) * x) = zeta^(j:ℕ) * (zeta * x) by ring]]
    exact h
  have hP4 : (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^4 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x)) =
      A1 * A2 * A3 * A4 * (RNotes.qPochhammerInfinity (zeta^4 * x^5) (x^5))^5 := by
    have h := prod_mixed_rot 4 x hx
    rw [show (∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^4 * (zeta^(j:ℕ) * x)) (zeta^(j:ℕ) * x))
        = ∏ j : Fin 5, RNotes.qPochhammerInfinity (zeta^(j:ℕ) * (zeta^4 * x)) (zeta^(j:ℕ) * x) by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show zeta^4 * (zeta^(j:ℕ) * x) = zeta^(j:ℕ) * (zeta^4 * x) by ring]]
    exact h
  have hB1B2 : (RNotes.qPochhammerInfinity (zeta * x^5) (x^5)) *
      (RNotes.qPochhammerInfinity (zeta^4 * x^5) (x^5)) =
      ch1QuadraticProduct (x^5) alpha 1 1 := by
    rw [Qa_eq (x^5) hx5]
  have hA : A1 * A2 * A3 * A4 = RNotes.eulerFunction (x^5) / RNotes.eulerFunction ((x^5)^5) := by
    dsimp only [A1, A2, A3, A4]
    exact A_prod_eq x hx
  rw [hP1, hP4, hA, ← hB1B2]
  ring

end RamanujanLostNotebook.PartI


