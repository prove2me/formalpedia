-- Prove2me | Definitions.hex_39.hex_36.Def_RNotes_PartII_Chapter04_Entry_4_2_12
-- name    : RNotes_PartII_Chapter04_Entry_4_2_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:50:28.200418+00:00
-- url     : https://prove2.me/theorems/3936e82b-fbcb-5af7-87cf-ff53b0762ac3
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_12
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_12 of the rnote repository at ff7e780a.

import Definitions.hex_c4.hex_47.Def_RNotes_PartII_Chapter04_Entry_4_2_12_WatsonLimit
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.2.12

Entry 4.2.12, notebook page 34 and printed page 87, states

    f(-q,-q^5) / phi(-q) = sum n>=0,
      (-q;q)_n q^(n^2+n) / ((q;q)_n (q;q^2)_(n+1)).

The formal proof follows the source's terminating Watson specialization.
The reciprocal parameters are removed at each finite termination index,
after which dominated convergence produces `psi(q^3)` on the transformed
side.  Gauss's product and an odd-product cancellation identify the printed
theta quotient.  A direct q-binomial proof would be genuinely elementary,
but no such dependency-closed route is currently used here.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_12

open RNotes
open scoped BigOperators

def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n * q ^ (n ^ 2 + n) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch q (q ^ 2) (n + 1))

noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

noncomputable def statement (q : ℂ) : Prop :=
  ramanujanTheta (-q) (-q ^ 5) / Chapter01.Entry_1_4_9.phiNeg q =
    rightSeries q

theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch q q n ≠ 0 ∧
        Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0 := by
  intro n
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ⟨finiteEulerPochhammer_ne_zero q hq n,
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 (n + 1)⟩

theorem sourceInfiniteTerm_eq_rightTerm (q : ℂ) (n : ℕ) :
    Watson.sourceInfiniteTerm q n = rightTerm q n := rfl

theorem sourceInfiniteSeries_eq_rightSeries (q : ℂ) :
    (∑' n : ℕ, Watson.sourceInfiniteTerm q n) = rightSeries q :=
  tsum_congr (sourceInfiniteTerm_eq_rightTerm q)

theorem thetaInfiniteSeries_eq_psi (q : ℂ) :
    (∑' n : ℕ, Watson.thetaInfiniteTerm q n) =
      Chapter01.Entry_1_6_6.psi (q ^ 3) := by
  rw [Chapter01.Entry_1_6_6.psi]
  apply tsum_congr
  intro n
  unfold Watson.thetaInfiniteTerm Chapter01.Entry_1_6_6.psiTerm
  rw [← pow_mul]

theorem theta_eq_oddProduct_mul_psi
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q) (-q ^ 5) =
      qPochhammerInfinity q (q ^ 2) * Chapter01.Entry_1_6_6.psi (q ^ 3) := by
  have h := Chapter03.Entry_3_4_5.theta_q_q5_eq_negOdd_mul_psiNeg3
    (q := -q) (by first | (have hsimpa_aux := hq; simp [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain] at hsimpa_aux; exact hsimpa_aux)
                        | (have hsimpa_aux := hq; simp [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
                        | exact hq
                        | (delta Chapter03.Entry_3_4_5.chapterDomain; simpa [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain] using hq)
                        | (delta chapterDomain; simpa [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain] using hq)
                        | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain]) | simp [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain])
                        | simpa [Chapter03.Entry_3_4_5.chapterDomain, chapterDomain] using hq ) (neg_ne_zero.mpr hq0)
  unfold Chapter03.Entry_3_4_5.psiNeg3 at h
  convert h using 1 <;> (try rfl) <;> ring_nf

theorem psi_div_euler_eq_theta_div_phi
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_6_6.psi (q ^ 3) / qPochhammerInfinity q q =
      ramanujanTheta (-q) (-q ^ 5) / Chapter01.Entry_1_4_9.phiNeg q := by
  have hqPoch : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hnegPoch : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hphi : Chapter01.Entry_1_4_9.phiNeg q ≠ 0 :=
    Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq
  have htheta := theta_eq_oddProduct_mul_psi q hq hq0
  have hodd := Chapter01.Entry_1_7_14.oddProduct_mul_negProduct q hq
  rw [Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]
  apply (div_eq_div_iff hqPoch (div_ne_zero hqPoch hnegPoch)).2
  field_simp [hqPoch, hnegPoch]
  rw [htheta]
  calc
    Chapter01.Entry_1_6_6.psi (q ^ 3) =
        1 * Chapter01.Entry_1_6_6.psi (q ^ 3) := by ring
    _ = (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) *
        Chapter01.Entry_1_6_6.psi (q ^ 3) := by rw [hodd]
    _ = qPochhammerInfinity (-q) q *
        (qPochhammerInfinity q (q ^ 2) *
          Chapter01.Entry_1_6_6.psi (q ^ 3)) := by ring

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [rightTerm, hn]

theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_6_6.psi (q ^ 3) =
        qPochhammerInfinity q q * rightSeries q ∧
      Chapter01.Entry_1_6_6.psi (q ^ 3) / qPochhammerInfinity q q =
        ramanujanTheta (-q) (-q ^ 5) / Chapter01.Entry_1_4_9.phiNeg q := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  constructor
  · simpa [thetaInfiniteSeries_eq_psi,
      sourceInfiniteSeries_eq_rightSeries] using
      Watson.watsonLimitIdentity q r hq0 hq hr
  · exact psi_div_euler_eq_theta_div_phi q hq hq0

theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero]
  · have hsource := (relationToSource q hq hq0).1
    have hnormalize := (relationToSource q hq hq0).2
    have hqPoch : qPochhammerInfinity q q ≠ 0 :=
      eulerPochhammerInfinity_ne_zero q hq
    unfold statement
    rw [← hnormalize]
    exact (div_eq_iff hqPoch).2 (by
      simpa [mul_comm] using hsource)

end RNotes.PartII.Chapter04.Entry_4_2_12


