-- Prove2me | Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
-- name    : RNotes_PartII_Chapter05_Entry_5_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:44:34.913487+00:00
-- url     : https://prove2.me/theorems/4087ea2c-5b4e-506c-8a35-77cfe32207c6
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_1
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_1 of the rnote repository at 10f18208.

import Definitions.hex_dc.hex_9a.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Limit

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.1

For `a ≠ 0` and `‖q‖ < 1`, the source identifies a unilateral product
series with Ramanujan's theta function divided by the even Euler product.
The theorem below retains the endpoint `q=0` from the printed disk.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_1

open RNotes

noncomputable section

/-- The exact domain printed for Entry 5.3.1. -/
def sourceDomain (a q : ℂ) : Prop :=
  a ≠ 0 ∧ ‖q‖ < 1

/-- The summand printed on the left side of Entry 5.3.1. -/
noncomputable def sourceTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) (q ^ 2) n *
      Upstream.finiteQPoch (-q / a) (q ^ 2) n * q ^ (2 * n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

noncomputable def sourceSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm a q n

/-- Entry 5.3.1 exactly as printed. -/
def statement (a q : ℂ) : Prop :=
  sourceSeries a q =
    ramanujanTheta (a * q ^ 3) (q ^ 3 / a) /
      qPochhammerInfinity (q ^ 2) (q ^ 2)

theorem sourceTerm_eq_leftTerm (a q : ℂ) (n : ℕ) :
    sourceTerm a q n = leftTerm a q n := by
  have hpow : (q ^ 2) ^ (n ^ 2) = q ^ (2 * n ^ 2) := by
    rw [← pow_mul]
  rw [sourceTerm, leftTerm, sourceBeta, hpow]
  ring

theorem sourceSeries_eq_leftSeries (a q : ℂ) :
    sourceSeries a q = leftSeries a q := by
  unfold sourceSeries leftSeries
  exact tsum_congr (sourceTerm_eq_leftTerm a q)

theorem sourceTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (sourceTerm a q) := by
  exact (sourceBeta_weighted_summable a q hq).congr
    (fun n => (sourceTerm_eq_leftTerm a q n).symm)

/-- The product-cleared identity on the punctured `q`-disk. -/
theorem crossMultipliedIdentity_of_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * sourceSeries a q =
      ramanujanTheta (a * q ^ 3) (q ^ 3 / a) := by
  rw [sourceSeries_eq_leftSeries]
  rw [limitingBailey_crossMultiplied a q ha hq hq0]
  exact alphaWeightedSeries_eq_ramanujanTheta a q ha hq

/-- The printed identity on the punctured `q`-disk. -/
theorem identity_of_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    statement a q := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  rw [statement, eq_div_iff hEuler]
  simpa [mul_comm] using crossMultipliedIdentity_of_ne_zero a q ha hq hq0

/-- The endpoint `q=0` belongs to the printed disk; both sides are one. -/
theorem identity_zero (a : ℂ) :
    statement a 0 := by
  have hfinite : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  have hsource : sourceSeries a 0 = 1 := by
    rw [sourceSeries]
    rw [tsum_eq_single 0]
    · simp [sourceTerm, hfinite]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n =>
          simp [sourceTerm, hfinite]
  have htheta : ramanujanTheta (a * 0 ^ 3) (0 ^ 3 / a) = 1 := by
    simpa using ramanujanTheta_right_zero (0 : ℂ)
  have hEuler : qPochhammerInfinity (0 ^ 2) (0 ^ 2) = 1 := by
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    rw [RNotes.PartII.Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
    norm_num
  rw [statement, hsource, htheta, hEuler, div_one]

/-- Faithful formalization of Part II, Entry 5.3.1. -/
theorem identity
    (a q : ℂ) (h : sourceDomain a q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero a
  · exact identity_of_ne_zero a q h.1 h.2 hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_1


