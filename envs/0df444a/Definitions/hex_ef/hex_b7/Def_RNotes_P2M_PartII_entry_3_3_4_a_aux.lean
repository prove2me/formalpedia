-- Prove2me | Definitions.hex_ef.hex_b7.Def_RNotes_P2M_PartII_entry_3_3_4_a_aux
-- name    : RNotes_P2M_PartII_entry_3_3_4_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:33:45.203418+00:00
-- url     : https://prove2.me/theorems/efb7694e-44ab-54a2-b073-1da04218e193
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_3_4_a_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_3_4_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_3_4_a_aux of the rnote repository at acdddf1a.

import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_3_4_a`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_3_4.product_eq_lambertSeries`; the two
summability obligations come from the absolute convergence of the two
unilateral halves of Ramanujan's `1ψ1` at `(A,B,Q,z)=(q,q⁴,q³,q)`, using the
telescoping specializations of the two coefficient families.
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- Summability of the first Lambert series. -/
lemma first_lambert_summable_334 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^n / (1 - q^(3*n+1))) := by
  by_cases hq0 : q = 0
  · subst q
    refine summable_of_hasFiniteSupport ((Set.finite_singleton (0:ℕ)).subset ?_)
    intro n hn
    simp only [Function.mem_support, Set.mem_singleton_iff] at hn ⊢
    by_contra hn0
    exact hn (by simp [zero_pow hn0])
  · have h1q : (1 - q) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      rw [← heq, norm_one] at hq
      exact lt_irrefl 1 hq
    have h := RNotes.PartII.Chapter03.RamanujanOnePsiOne.positiveTerm_summable
      (RNotes.PartII.Chapter03.Entry_3_3_4.specializedDomain q hq hq0)
      (RNotes.PartII.Chapter03.Entry_3_3_4.specializedDenominators q hq hq0)
    have h' : Summable (fun n : ℕ => (1-q) * (q^n / (1 - q^(3*n+1)))) :=
      (summable_congr
        (fun n => RNotes.PartII.Chapter03.Entry_3_3_4.positiveTerm_specialization q hq n)).mp h
    exact (summable_mul_left_iff h1q).mp h'

/-- Summability of the second Lambert series. -/
lemma second_lambert_summable_334 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(2*n+1) / (1 - q^(3*n+2))) := by
  by_cases hq0 : q = 0
  · subst q
    have hzero : (fun n : ℕ => (0:ℂ)^(2*n+1) / (1 - (0:ℂ)^(3*n+2))) = 0 := by
      funext n
      rw [zero_pow (by omega : 2*n+1 ≠ 0)]
      simp
    rw [hzero]
    exact summable_zero
  · have h1q : (1 - q) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      rw [← heq, norm_one] at hq
      exact lt_irrefl 1 hq
    have h := RNotes.PartII.Chapter03.RamanujanOnePsiOne.negativeTerm_summable
      (RNotes.PartII.Chapter03.Entry_3_3_4.specializedDomain q hq hq0)
      (RNotes.PartII.Chapter03.Entry_3_3_4.specializedDenominators q hq hq0)
    have h' : Summable (fun n : ℕ => -(1-q) * (q^(2*n+1) / (1 - q^(3*n+2)))) :=
      (summable_congr
        (fun n => RNotes.PartII.Chapter03.Entry_3_3_4.negativeTerm_specialization q hq hq0 n)).mp h
    exact (summable_mul_left_iff (neg_ne_zero.mpr h1q)).mp h'

/-- The Lambert-series identity. -/
lemma lambert_identity_334 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q^n / (1 - q^(3*n+1))) -
        (∑' n : ℕ, q^(2*n+1) / (1 - q^(3*n+2))) =
      (qPochInf (q^3) (q^3))^3 / qPochInf q q := by
  have h := RNotes.PartII.Chapter03.Entry_3_3_4.product_eq_lambertSeries q hq
  have hleft : RNotes.PartII.Chapter03.Entry_3_3_4.firstLambertSeries q =
      ∑' n : ℕ, q^n / (1 - q^(3*n+1)) := rfl
  have hright : RNotes.PartII.Chapter03.Entry_3_3_4.secondLambertSeries q =
      ∑' n : ℕ, q^(2*n+1) / (1 - q^(3*n+2)) := rfl
  have hprod : RNotes.PartII.Chapter03.Entry_3_3_4.sourceProduct q =
      (qPochInf (q^3) (q^3))^3 / qPochInf q q := by
    simp [RNotes.PartII.Chapter03.Entry_3_3_4.sourceProduct,
      qPochInf_eq_qPochhammerInfinity]
  rw [hleft, hright, hprod] at h
  exact h.symm

end

end RamanujanLostNotebook.PartII


