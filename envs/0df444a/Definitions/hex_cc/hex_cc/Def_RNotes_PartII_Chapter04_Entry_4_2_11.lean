-- Prove2me | Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11
-- name    : RNotes_PartII_Chapter04_Entry_4_2_11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:42:42.09497+00:00
-- url     : https://prove2.me/theorems/cccc0626-ca45-5bdf-816b-59c898099dd5
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_11
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_11` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_11 of the rnote repository at 968ff9e5.

import Definitions.hex_4a.hex_65.Def_RNotes_PartII_Chapter04_Entry_4_2_11_WatsonLimit
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.11

Entry 4.2.11, notebook page 41 and printed page 87, states

    f(q,q^5) / psi(q) = sum n>=0,
      (-1)^n (q;q^2)_n q^(n(n+2)) / (q^4;q^4)_n.

The formal proof retains the source's terminating Watson specialization.  Its
two infinite parameters are first taken through homogeneous reciprocal
coordinates at fixed termination index; dominated convergence is used only
after the resulting finite identity is regular.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_11

open RNotes
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n *
      q ^ (n * (n + 2)) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  ramanujanTheta q (q ^ 5) / Chapter01.Entry_1_6_6.psi q = rightSeries q

theorem norm_four_lt_one (q : ℂ) (hq : chapterDomain q) : ‖q ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The printed disk excludes every zero of `(q^4;q^4)_n`. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0 :=
  finiteEulerPochhammer_ne_zero (q ^ 4) (norm_four_lt_one q hq)

theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := rfl

theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

/-- Splitting the bilateral theta into nonnegative and negative integers
identifies the two monomials in the finite Watson kernel. -/
theorem thetaInfiniteSeries_eq_theta
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, Watson.thetaInfiniteTerm q k) =
      ramanujanTheta q (q ^ 5) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpositive : Summable (thetaNatTerm (q ^ 5) (q ^ 6)) :=
    summable_thetaNatTerm (q ^ 5) (q ^ 6) hq6
  have hnegative : Summable (fun n : ℕ => thetaNatTerm q (q ^ 6) (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_thetaNatTerm q (q ^ 6) hq6)
  have hterms : ramanujanThetaTerm (q ^ 5) q =
      Int.rec (motive := fun _ => ℂ)
        (thetaNatTerm (q ^ 5) (q ^ 6))
        (fun n => thetaNatTerm q (q ^ 6) (n + 1)) := by
    funext z
    cases z with
    | ofNat n =>
        change ramanujanThetaTerm (q ^ 5) q (n : ℤ) =
          thetaNatTerm (q ^ 5) (q ^ 6) n
        rw [ramanujanThetaTerm_natCast]
        rw [show q ^ 5 * q = q ^ 6 by ring]
    | negSucc n =>
        change ramanujanThetaTerm (q ^ 5) q (Int.negSucc n) =
          thetaNatTerm q (q ^ 6) (n + 1)
        rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
          ramanujanThetaTerm_neg_natCast]
        rw [show q ^ 5 * q = q ^ 6 by ring]
  have hsplit :
      ramanujanTheta (q ^ 5) q =
        (∑' n : ℕ, thetaNatTerm (q ^ 5) (q ^ 6) n) +
          ∑' n : ℕ, thetaNatTerm q (q ^ 6) (n + 1) := by
    unfold ramanujanTheta
    rw [hterms, tsum_int_rec hpositive hnegative]
  have hkernel : ∀ k : ℕ,
      Watson.thetaInfiniteTerm q k =
        thetaNatTerm (q ^ 5) (q ^ 6) k +
          thetaNatTerm q (q ^ 6) (k + 1) := by
    intro k
    have hfirst :
        q ^ (3 * k ^ 2 + 2 * k) =
          thetaNatTerm (q ^ 5) (q ^ 6) k := by
      unfold thetaNatTerm
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have hchoose :=
        RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
      nlinarith
    have hsecond :
        q ^ (3 * k ^ 2 + 4 * k + 1) =
          thetaNatTerm q (q ^ 6) (k + 1) := by
      unfold thetaNatTerm
      rw [← pow_mul, ← pow_add]
      congr 1
      have hchoose :=
        RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (k + 1)
      nlinarith
    unfold Watson.thetaInfiniteTerm
    calc
      (1 + q ^ (2 * k + 1)) * q ^ (3 * k ^ 2 + 2 * k) =
          q ^ (3 * k ^ 2 + 2 * k) + q ^ (3 * k ^ 2 + 4 * k + 1) := by
            rw [add_mul, one_mul, ← pow_add]
            congr 1
            ring
      _ = thetaNatTerm (q ^ 5) (q ^ 6) k +
          thetaNatTerm q (q ^ 6) (k + 1) := by rw [hfirst, hsecond]
  rw [RNotes.PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm q (q ^ 5)]
  rw [hsplit]
  rw [← hpositive.tsum_add hnegative]
  exact tsum_congr hkernel

/-- The source's factor `1+q` shifts the Watson prefactor to Gauss's product
for `psi`; no Jacobi product is needed in this normalization step. -/
theorem specializedPrefactor_eq_psi
    (q : ℂ) (hq : chapterDomain q) :
    (1 + q) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (q ^ 3) (q ^ 2)) =
      Chapter01.Entry_1_6_6.psi q := by
  have hQ : ‖q ^ 2‖ < 1 := Chapter04.Entry_4_2_7.norm_sq_lt_one q hq
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP3 : qPochhammerInfinity (q ^ 3) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 2)
      hq3norm hQ
  have h1q : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hq1
    have hqnorm : ‖q‖ < 1 := hq
    have : ‖q‖ = 1 := by rw [← hq1]; norm_num
    linarith
  have hsplit2 := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) (q ^ 2) hQ 1
  have hsplitq := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ 1
  simp [Upstream.finiteQPoch] at hsplit2 hsplitq
  rw [← Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi q hq]
  rw [hsplit2, hsplitq]
  field_simp [hP3, h1q]
  ring

theorem psi_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_6_6.psi q ≠ 0 :=
  Chapter04.Entry_4_2_7.psi_ne_zero q hq

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 5) =
      Chapter01.Entry_1_6_6.psi q * rightSeries q := by
  have hwatson := Watson.watsonLimitIdentity q hq0 hq
  rw [thetaInfiniteSeries_eq_theta q hq,
    specializedPrefactor_eq_psi q hq,
    sourceInfiniteSeries_eq_rightSeries q] at hwatson
  simpa [mul_comm] using hwatson

/-- Entry 4.2.11 exactly as printed, with ordinary division justified by
Gauss-product nonvanishing on the source disk. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0 (by
      norm_num [Chapter01.Entry_1_6_6.chapterDomain])
    have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
      simpa [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base] using hpsi
    simp [statement, ramanujanTheta_right_zero, hpsi0]
  · unfold statement
    exact (div_eq_iff (psi_ne_zero q hq)).2 (by
      simpa [mul_comm] using relationToSource q hq hq0)

end RNotes.PartII.Chapter04.Entry_4_2_11


