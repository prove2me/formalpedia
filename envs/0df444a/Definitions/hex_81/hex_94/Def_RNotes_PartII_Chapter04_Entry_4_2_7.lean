-- Prove2me | Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
-- name    : RNotes_PartII_Chapter04_Entry_4_2_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:25:54.713259+00:00
-- url     : https://prove2.me/theorems/81941675-f76d-5c80-8d8f-dc946c095657
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_7
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_7 of the rnote repository at 10f18208.

import Definitions.hex_f0.hex_ae.Def_RNotes_PartII_Chapter04_Entry_4_2_7_WatsonLimit
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.7

Entry 4.2.7, notebook page 41 and printed page 85, states

    phi(q^3) / psi(q) = sum n>=0,
      (-1)^n (q;q^2)_n q^(n^2) / (q^4;q^4)_n.

The source obtains the identity from Watson's transformation by replacing its
base by `q^2`, taking `alpha -> 1`, setting `beta=-1` and `delta=q`, and then
letting `gamma`, `epsilon`, and the terminating index tend to infinity.  The
formal proof retains that finite Watson route.  A homogeneous two-reciprocal
continuation makes the two infinite-parameter limits ordinary polynomial
specializations before the terminating limit is taken.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_7

open RNotes
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  Chapter03.Entry_3_6_4.phi (q ^ 3) /
      Chapter01.Entry_1_6_6.psi q =
    rightSeries q

theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem norm_four_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0 := by
  exact finiteEulerPochhammer_ne_zero (q ^ 4) (norm_four_lt_one q hq)

theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := by
  have hpair := Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (q ^ 2) (q ^ 2) n
  unfold Watson.sourceInfiniteTerm rightTerm
  rw [hpair]
  congr 2 <;> ring

theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

theorem oddProduct_ne_zero (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq
    (norm_sq_lt_one q hq)

theorem specializedProductQuotient_eq_psi
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) =
      Chapter01.Entry_1_6_6.psi q := by
  have hreciprocal := Chapter01.Entry_1_7_14.oddProduct_mul_negProduct q hq
  apply (div_eq_iff (oddProduct_ne_zero q hq)).2
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) * 1 := by ring
    _ = (qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q) q) *
        qPochhammerInfinity q (q ^ 2) := by
      rw [← hreciprocal]
      ring

theorem psi_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_6_6.psi q ≠ 0 := by
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  exact mul_ne_zero
    (eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq)

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    have hpsi : Chapter01.Entry_1_6_6.psi 0 = 1 := by
      simpa [Chapter03.Entry_3_6_4.psi] using
        Chapter03.Entry_3_6_4.psi_zero
    simp [statement, Chapter03.Entry_3_6_4.phi_zero, hpsi]
  · have hwatson := Watson.watsonLimitIdentity q hq0 hq
    rw [← Watson.phi_cube_eq_theta_limit q hq,
      specializedProductQuotient_eq_psi q hq,
      sourceInfiniteSeries_eq_rightSeries q] at hwatson
    unfold statement
    exact (div_eq_iff (psi_ne_zero q hq)).2 (by
      simpa [mul_comm] using hwatson)

end RNotes.PartII.Chapter04.Entry_4_2_7


