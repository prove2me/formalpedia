-- Prove2me | Definitions.hex_7d.hex_d3.Def_RNotes_PartII_Chapter04_Entry_4_2_8
-- name    : RNotes_PartII_Chapter04_Entry_4_2_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:11:35.197754+00:00
-- url     : https://prove2.me/theorems/7dd350f3-2a33-58e9-b2b7-bc6ebbdd9e13
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_8
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_8 of the rnote repository at ff7e780a.

import Definitions.hex_a4.hex_8d.Def_RNotes_PartII_Chapter04_Entry_4_2_8_WatsonLimit
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.8

Entry 4.2.8, notebook page 34 and printed pages 85--86, states

    phi(-q^3) / phi(-q) = sum n>=0,
      (-1;q)_n q^(n^2) / ((q;q)_n (q;q^2)_n).

The source specializes Watson's transformation with the two parameters
`sqrt(q)` and `-sqrt(q)`, then lets two further parameters and the terminating
index tend to infinity before taking `alpha -> 1`.  The formal proof avoids a
global square-root choice: an arbitrary paired root is used only inside the
finite certificate, where every occurrence is eliminated by its square.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_8

open RNotes
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-1) q n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch q q n * Upstream.finiteQPoch q (q ^ 2) n)

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  Chapter01.Entry_1_4_9.phiNeg (q ^ 3) /
      Chapter01.Entry_1_4_9.phiNeg q =
    rightSeries q

theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem norm_cube_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch q q n ≠ 0 ∧
        Upstream.finiteQPoch q (q ^ 2) n ≠ 0 := by
  intro n
  exact ⟨finiteEulerPochhammer_ne_zero q hq n,
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
      (norm_sq_lt_one q hq) n⟩

theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n :=
  rfl

theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q := by
  exact tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

theorem thetaLimit_div_euler_eq_phiRatio
    (q : ℂ) (hq0 : q ≠ 0) (hq : chapterDomain q) :
    (1 + ∑' m : ℕ, Watson.thetaPositiveTerm q m) /
        qPochhammerInfinity q q =
      Chapter01.Entry_1_4_9.phiNeg (q ^ 3) /
        Chapter01.Entry_1_4_9.phiNeg q := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq3 : ‖q ^ 3‖ < 1 := norm_cube_lt_one q hq
  have htheta := ramanujanTheta_eq_thetaProduct
    q (q ^ 2) hq0 hq2 (by
      simpa [show q * q ^ 2 = q ^ 3 by ring] using hq3)
  have hsplit :=
    Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three
      (-q) q hq
  rw [show (-q) * q = -(q ^ 2) by ring,
    show (-q) * q ^ 2 = -(q ^ 3) by ring] at hsplit
  have hqPoch : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hnegq : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hq3Poch : qPochhammerInfinity (q ^ 3) (q ^ 3) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 3) hq3
  have hnegq3 : qPochhammerInfinity (-(q ^ 3)) (q ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 3)) (q ^ 3) (by simpa using hq3) hq3
  rw [← Watson.ramanujanTheta_eq_theta_limit q hq, htheta]
  unfold ramanujanThetaProduct
  rw [show q * q ^ 2 = q ^ 3 by ring]
  rw [Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq,
    Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient (q ^ 3) hq3]
  field_simp [hqPoch, hnegq, hq3Poch, hnegq3]
  rw [hsplit]

theorem phiNeg_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg q ≠ 0 :=
  Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

theorem relationToSource
    (q r : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (hr : r ^ 2 = q) :
    1 + ∑' m : ℕ, Watson.thetaPositiveTerm q m =
        qPochhammerInfinity q q * rightSeries q ∧
      (1 + ∑' m : ℕ, Watson.thetaPositiveTerm q m) /
          qPochhammerInfinity q q =
        Chapter01.Entry_1_4_9.phiNeg (q ^ 3) /
          Chapter01.Entry_1_4_9.phiNeg q := by
  constructor
  · simpa only [sourceInfiniteSeries_eq_rightSeries] using
      Watson.watsonLimitIdentity q r hq0 hq hr
  · exact thetaLimit_div_euler_eq_phiRatio q hq0 hq

theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero]
  · rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with
      ⟨r, hr⟩
    have hsource := (relationToSource q r hq hq0 hr).1
    have hnormalize := thetaLimit_div_euler_eq_phiRatio q hq0 hq
    have hqPoch : qPochhammerInfinity q q ≠ 0 :=
      eulerPochhammerInfinity_ne_zero q hq
    unfold statement
    rw [← sourceInfiniteSeries_eq_rightSeries] at hsource ⊢
    rw [← hnormalize]
    exact (div_eq_iff hqPoch).2 (by
      simpa [mul_comm] using hsource)

end RNotes.PartII.Chapter04.Entry_4_2_8


