-- Prove2me | Definitions.hex_ad.hex_38.Def_RNotes_PartII_Chapter05_Entry_5_3_7
-- name    : RNotes_PartII_Chapter05_Entry_5_3_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:41:48.141963+00:00
-- url     : https://prove2.me/theorems/ad383e46-4add-5e5d-b9cd-83c3741b1ddf
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_7
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_7 of the rnote repository at ff7e780a.

import Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11
import Definitions.hex_39.hex_36.Def_RNotes_PartII_Chapter04_Entry_4_2_12
import Definitions.hex_ca.hex_cf.Def_RNotes_PartII_Chapter05_Entry_5_3_6

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.3.7

The source observes that Entry 4.2.11 records the same identity in a slightly
different form.  Replacing its nome by `-q` cancels the two parity signs in
the unilateral summand.  Jacobi's product and Gauss's product then convert
the resulting theta quotient to the quotient printed here.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_7

open RNotes

noncomputable section

/-- The inherited Chapter 5 disk. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed in Entry 5.3.7. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2 + 2 * n) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

def statement (q : ℂ) : Prop :=
  sourceSeries q =
    Chapter01.Entry_1_6_6.psi (q ^ 3) / eulerFunction (q ^ 4)

/-- Every quotient displayed by the source has its ordinary complex
meaning on the inherited disk. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    eulerFunction (q ^ 4) ≠ 0

theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  simpa [DenominatorAdmissible, sourceDomain,
    Entry_5_3_6.DenominatorAdmissible, Entry_5_3_6.sourceDomain] using
    Entry_5_3_6.sourceDomain_denominatorAdmissible q hq

/-- The parity signs introduced by substituting `-q` in Entry 4.2.11
cancel pointwise. -/
theorem sourceTerm_eq_entry4211 (q : ℂ) (n : ℕ) :
    sourceTerm q n = Chapter04.Entry_4_2_11.rightTerm (-q) n := by
  have heven : Even (n + n * (n + 2)) := by
    rw [show n + n * (n + 2) = n * (n + 1) + 2 * n by ring]
    exact (Nat.even_mul_succ_self n).add (even_two_mul n)
  have hsign :
      (-1 : ℂ) ^ n * (-q) ^ (n * (n + 2)) =
        q ^ (n ^ 2 + 2 * n) := by
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow, ← mul_assoc,
      ← pow_add, heven.neg_one_pow, one_mul]
    congr 1
    ring
  unfold sourceTerm Chapter04.Entry_4_2_11.rightTerm
  rw [show (-q) ^ 2 = q ^ 2 by ring,
    show (-q) ^ 4 = q ^ 4 by ring]
  rw [show
      (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
          (-q) ^ (n * (n + 2)) =
        Upstream.finiteQPoch (-q) (q ^ 2) n *
          q ^ (n ^ 2 + 2 * n) by
    calc
      _ = Upstream.finiteQPoch (-q) (q ^ 2) n *
          ((-1 : ℂ) ^ n * (-q) ^ (n * (n + 2))) := by ring
      _ = _ := by rw [hsign]]

theorem sourceSeries_eq_entry4211 (q : ℂ) :
    sourceSeries q = Chapter04.Entry_4_2_11.rightSeries (-q) := by
  exact tsum_congr (sourceTerm_eq_entry4211 q)

theorem sourceTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (sourceTerm q) := by
  have h := Chapter04.Entry_4_2_11.Watson.sourceInfiniteTerm_summable
    (-q) (by simpa [sourceDomain] using hq)
  exact h.congr (fun n => (sourceTerm_eq_entry4211 q n).symm)

private theorem pow_mul_triangular (q : ℂ) (n : ℕ) :
    q ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n ^ 2 + 2 * n) := by
  rw [← pow_mul, ← pow_add, RNotesQseries.two_mul_triangular]
  congr 1
  ring

/-- Entry 4.2.3 with the source's parameters: base `q^2` and
`(a,b,c)=(1,q,1)`. -/
theorem entry423SourceStatement
    (q : ℂ) (hq : sourceDomain q) :
    Chapter04.Entry_4_2_3.sourceStatement 1 q 1 (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hb : Chapter04.Entry_4_2_3.DenominatorAdmissible q (q ^ 2) := by
    unfold Chapter04.Entry_4_2_3.DenominatorAdmissible
      Chapter01.Entry_1_3_2.DenominatorAdmissible
    intro n
    simpa [show (-q) * q ^ 2 = -(q ^ 3) by ring] using
      finiteQPoch_ne_zero_of_norm_lt_one (-(q ^ 3)) (q ^ 2)
        (by simpa using hq3) hq2 n
  have hc : Chapter04.Entry_4_2_3.DenominatorAdmissible 1 (q ^ 2) := by
    unfold Chapter04.Entry_4_2_3.DenominatorAdmissible
      Chapter01.Entry_1_3_2.DenominatorAdmissible
    intro n
    simpa using finiteQPoch_ne_zero_of_norm_lt_one (-(q ^ 2)) (q ^ 2)
      (by simpa using hq2) hq2 n
  exact Chapter04.Entry_4_2_3.identity 1 q 1 (q ^ 2) hq2 hb hc

/-- The printed Entry 4.2.3 specialization has exactly the Entry 5.3.7
summand on its left side. -/
theorem sourceTerm_eq_sourceLeftTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    sourceTerm q n =
      Chapter04.Entry_4_2_3.leftTerm (q ^ 2) q 1 (q ^ 2) n := by
  have hhom := Chapter04.Entry_4_2_3.literalPoch_mul_pow_eq_homogeneousPoch
    (q ^ 2) q (q ^ 2) hq0 n
  have hparam : -(q ^ 2) / q = -q := by
    field_simp [hq0]
  rw [hparam] at hhom
  have hden := Chapter02.Entry_2_3_1.finiteQPoch_mul_neg
    (q ^ 2) (q ^ 2) n
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hden
  unfold sourceTerm Chapter04.Entry_4_2_3.leftTerm
  simp only [neg_one_mul]
  rw [← hhom, hden]
  congr 1
  rw [mul_assoc, pow_mul_triangular]

theorem sourceSeries_eq_sourceLeftSeries (q : ℂ) (hq0 : q ≠ 0) :
    sourceSeries q =
      Chapter04.Entry_4_2_3.leftSeries (q ^ 2) q 1 (q ^ 2) := by
  exact tsum_congr (sourceTerm_eq_sourceLeftTerm q hq0)

/-- Gauss's product at `-q`, normalized to the odd product used by the
Jacobi factorization of `f(-q,-q^5)`. -/
theorem psiNeg_eq_oddProduct_mul_eulerFour
    (q : ℂ) (hq : sourceDomain q) :
    Chapter01.Entry_1_6_6.psi (-q) =
      qPochhammerInfinity q (q ^ 2) * eulerFunction (q ^ 4) := by
  have hpsi := Entry_5_3_6.psiNeg_mul_negProduct_eq_eulerFour q hq
  have hodd := Chapter01.Entry_1_7_14.oddProduct_mul_negProduct q hq
  calc
    Chapter01.Entry_1_6_6.psi (-q) =
        1 * Chapter01.Entry_1_6_6.psi (-q) := by ring
    _ = (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) *
        Chapter01.Entry_1_6_6.psi (-q) := by rw [hodd]
    _ = qPochhammerInfinity q (q ^ 2) *
        (Chapter01.Entry_1_6_6.psi (-q) *
          qPochhammerInfinity (-q) q) := by ring
    _ = qPochhammerInfinity q (q ^ 2) *
        eulerFunction (q ^ 4) := by rw [hpsi]

/-- The quotient in Entry 4.2.11 at `-q` is the quotient printed in
Entry 5.3.7. -/
theorem quotientBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q) (-q ^ 5) /
        Chapter01.Entry_1_6_6.psi (-q) =
      Chapter01.Entry_1_6_6.psi (q ^ 3) /
        eulerFunction (q ^ 4) := by
  have hpsi : Chapter01.Entry_1_6_6.psi (-q) ≠ 0 :=
    Chapter04.Entry_4_2_11.psi_ne_zero (-q) (by
      simpa [Chapter04.Entry_4_2_11.chapterDomain, sourceDomain] using hq)
  have heuler := (sourceDomain_denominatorAdmissible q hq).2
  apply (div_eq_div_iff hpsi heuler).2
  rw [Chapter04.Entry_4_2_12.theta_eq_oddProduct_mul_psi q hq hq0,
    psiNeg_eq_oddProduct_mul_eulerFour q hq]
  ring

@[simp] theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  rw [sourceSeries_eq_entry4211, neg_zero,
    Chapter04.Entry_4_2_11.rightSeries_zero]

theorem identity_zero : statement 0 := by
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0 (by
    norm_num [Chapter01.Entry_1_6_6.chapterDomain])
  have hpsi0 : Chapter01.Entry_1_6_6.psi 0 = 1 := by
    simpa [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base] using hpsi
  simp [statement, hpsi0, eulerFunction_zero]

/-- The source's two stated derivations: its printed Entry 4.2.3 left
specialization and its explicit equivalence with Entry 4.2.11. -/
theorem relationToSource
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    Chapter04.Entry_4_2_3.sourceStatement 1 q 1 (q ^ 2) ∧
      sourceSeries q =
        Chapter04.Entry_4_2_3.leftSeries (q ^ 2) q 1 (q ^ 2) ∧
      sourceSeries q = Chapter04.Entry_4_2_11.rightSeries (-q) ∧
      (Chapter04.Entry_4_2_11.statement (-q) ↔ statement q) := by
  refine ⟨entry423SourceStatement q hq,
    sourceSeries_eq_sourceLeftSeries q hq0,
    sourceSeries_eq_entry4211 q, ?_⟩
  rw [Chapter04.Entry_4_2_11.statement, statement,
    show (-q) ^ 5 = -q ^ 5 by ring,
    ← sourceSeries_eq_entry4211 q, quotientBridge q hq hq0]
  exact eq_comm

/-- Entry 5.3.7 exactly as printed, including the zero endpoint. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact (relationToSource q hq hq0).2.2.2.mp
      (Chapter04.Entry_4_2_11.identity (-q) (by
        simpa [Chapter04.Entry_4_2_11.chapterDomain, sourceDomain] using hq))

end

end RNotes.PartII.Chapter05.Entry_5_3_7


