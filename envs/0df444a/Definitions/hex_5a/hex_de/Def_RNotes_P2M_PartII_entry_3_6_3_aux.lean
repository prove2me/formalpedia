-- Prove2me | Definitions.hex_5a.hex_de.Def_RNotes_P2M_PartII_entry_3_6_3_aux
-- name    : RNotes_P2M_PartII_entry_3_6_3_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:42.351651+00:00
-- url     : https://prove2.me/theorems/5ade9f83-10b9-528b-a9aa-e9f04f89d2f1
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_6_3_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_6_3_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_6_3_aux of the rnote repository at ff7e780a.

import Definitions.hex_29.hex_cd.Def_RamanujanLostNotebook_PartII_ch03_ch03FourthRoot
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_4f.hex_56.Def_RNotes_PartII_Chapter03_Entry_3_6_3
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_6_3`.

The node is `RNotes.PartII.Chapter03.Entry_3_6_3.sourceStatement q r a b`
with `r = ch03FourthRoot q`, obtained from `relationToSource` using
`r^4 = q`.  The six summability obligations are proved directly with
majorants (the literal terms differ from the denominator-free terms by a
bounded finite-prefix factor).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

/-- The coherent fourth root satisfies `r^4 = q`. -/
lemma ch03FourthRoot_pow_four (q : ℂ) : ch03FourthRoot q ^ 4 = q := by
  unfold ch03FourthRoot
  by_cases hq0 : q = 0
  · simp [hq0]
  · simp only [hq0, if_false]
    rw [← Complex.exp_nat_mul]
    change Complex.exp ((4 : ℂ) * (Complex.log q / 4)) = q
    rw [show (4 : ℂ) * (Complex.log q / 4) = Complex.log q by ring]
    exact Complex.exp_log hq0

/-- The coherent fourth root lies in the open unit disk. -/
lemma norm_ch03FourthRoot_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖ch03FourthRoot q‖ < 1 :=
  RNotes.PartII.Chapter03.Entry_3_6_3.chapterDomain_of_fourthRoot hq (ch03FourthRoot_pow_four q)

/-- The rnote `LiteralRegular` hypothesis from the node's hypotheses. -/
lemma literalRegular_363 (q a b : ℂ) (hb : b ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧
      qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    RNotes.PartII.Chapter03.Entry_3_6_3.LiteralRegular b (ch03FourthRoot q) := by
  have hbase : RNotes.PartII.Chapter03.Entry_3_6_3.base (ch03FourthRoot q) = q := by
    rw [RNotes.PartII.Chapter03.Entry_3_6_3.base, ch03FourthRoot_pow_four]
  refine ⟨hb, ?_, ?_⟩
  · intro n
    have hbq : b * RNotes.PartII.Chapter03.Entry_3_6_3.base (ch03FourthRoot q) = b * q := by
      rw [hbase]
    rw [← qPoch_eq_finiteQPoch, hbq, hbase]
    exact (hfin n).1
  · intro n
    rw [← qPoch_eq_finiteQPoch, hbase]
    exact (hfin n).2

/-- Summability of the bilateral theta factor. -/
lemma theta_summable_363 (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun z : ℤ => ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) := by
  set r : ℂ := ch03FourthRoot q with hrdef
  have hr : ‖r‖ < 1 := by
    have h := RNotes.PartII.Chapter03.Entry_3_6_3.chapterDomain_of_fourthRoot hq
      (ch03FourthRoot_pow_four q)
    simpa [RNotes.PartII.Chapter03.Entry_3_6_3.chapterDomain] using h
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hpos : Summable (fun n : ℕ => a ^ (n : ℤ) * r ^ ((n : ℤ) ^ 2)) := by
    refine (RNotes.summable_thetaNatTerm (a * r) (r ^ 2) hr2).congr ?_
    intro n
    have hsq : ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [hsq, zpow_natCast, zpow_natCast]
    rw [RNotes.thetaNatTerm, mul_pow, ← pow_mul]
    have htwo := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    rw [show 2 * Nat.choose n 2 = n ^ 2 - n by omega]
    rw [mul_assoc, ← pow_add]
    rw [show n + (n ^ 2 - n) = n ^ 2 by omega]
  have hneg : Summable (fun n : ℕ => a ^ (-(n : ℤ)) * r ^ ((-(n : ℤ)) ^ 2)) := by
    refine (RNotes.summable_thetaNatTerm (a⁻¹ * r) (r ^ 2) hr2).congr ?_
    intro n
    have hsq : ((-(n : ℤ)) ^ 2) = ((n ^ 2 : ℕ) : ℤ) := by push_cast; ring
    have hnegpow : a ^ (-(n : ℤ)) = (a⁻¹) ^ n := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hsq, zpow_natCast, hnegpow]
    rw [RNotes.thetaNatTerm, mul_pow, ← pow_mul]
    have htwo := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    rw [show 2 * Nat.choose n 2 = n ^ 2 - n by omega]
    rw [mul_assoc, ← pow_add]
    rw [show n + (n ^ 2 - n) = n ^ 2 by omega]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hpos, hneg⟩

/-- Summability of the unilateral Euler factor. -/
lemma euler_summable_363 (q a b : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ =>
      ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) * ((ch03FourthRoot q) ^ (m^2))) /
        (qPoch q q (m)))) := by
  have hr : RNotes.PartII.Chapter03.Entry_3_6_3.chapterDomain (ch03FourthRoot q) :=
    RNotes.PartII.Chapter03.Entry_3_6_3.chapterDomain_of_fourthRoot hq (ch03FourthRoot_pow_four q)
  refine (RNotes.PartII.Chapter03.Entry_3_6_3.sourceEulerTerm_summable
    (ch03FourthRoot q) a b hr).congr ?_
  intro m
  simp only [RNotes.PartII.Chapter03.Entry_3_6_3.sourceEulerTerm,
    RNotes.PartII.Chapter03.Entry_3_6_3.base, ch03FourthRoot_pow_four,
    qPoch_eq_finiteQPoch]

/-- Summability of the odd positive series. -/
lemma oddPositive_summable_363 (q a b : ℂ) (hq : ‖q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧
      qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    Summable (fun n : ℕ => ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n))))) := by
  have hinf : RNotes.qPochhammerInfinity (b * q) q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact (hfin n).1
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (b * q) q hq hinf
  have hK : 0 ≤ ‖a‖⁻¹ ^ 2 := sq_nonneg _
  have hmajor : Summable
      (fun n : ℕ => C * ((‖a‖⁻¹ ^ 2)^n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      (‖a‖⁻¹ ^ 2) q hK hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have htri : RNotesQseries.triangular n ≤ n ^ 2 + n := by
    have h2 := RNotesQseries.two_mul_triangular n
    rw [show n * (n+1) = n^2 + n by ring] at h2
    omega
  have haK : (‖a‖ ^ (2*n))⁻¹ = (‖a‖⁻¹ ^ 2)^n := by
    rw [show ‖a‖ ^ (2*n) = (‖a‖ ^ 2)^n by rw [pow_mul]]
    simp only [inv_pow]
  calc
    ‖q ^ (n^2+n) / (a^(2*n) * qPoch (b*q) q n)‖
        = ‖q‖^(n^2+n) / (‖a‖^(2*n) * ‖RNotes.Upstream.finiteQPoch (b*q) q n‖) := by
          simp only [qPoch_eq_finiteQPoch, norm_div, norm_mul, norm_pow]
    _ = (‖q‖^(n^2+n) * (‖a‖^(2*n))⁻¹) *
          ‖(RNotes.Upstream.finiteQPoch (b*q) q n)⁻¹‖ := by
          rw [div_eq_mul_inv, mul_inv, ← norm_inv]; ring
    _ = (‖q‖^(n^2+n) * (‖a‖⁻¹ ^ 2)^n) *
          ‖(RNotes.Upstream.finiteQPoch (b*q) q n)⁻¹‖ := by
          rw [haK]
    _ ≤ (‖q‖^(RNotesQseries.triangular n) * (‖a‖⁻¹ ^ 2)^n) * C := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (norm_nonneg q) hq.le htri) (pow_nonneg hK n)
          · exact hC n
          · exact norm_nonneg _
          · exact mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK n)
    _ = C * ((‖a‖⁻¹ ^ 2)^n * ‖q ^ RNotesQseries.triangular n‖) := by
          rw [norm_pow]; ring

/-- Summability of the odd negative series. -/
lemma oddNegative_summable_363 (q a b : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) * (b ^ (n+1))) *
        (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1)))) := by
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (1 / b) q hq
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK : 0 ≤ ‖a‖ ^ 2 * ‖b‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hmajor : Summable
      (fun n : ℕ => C * ((‖a‖ ^ 2 * ‖b‖) * ((‖a‖ ^ 2 * ‖b‖)^n *
        ‖q ^ RNotesQseries.triangular n‖))) :=
    ((RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      (‖a‖ ^ 2 * ‖b‖) q hK hq).mul_left (‖a‖ ^ 2 * ‖b‖)).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have htri : RNotesQseries.triangular n = n * (n + 1) / 2 := by
    have h2 := RNotesQseries.two_mul_triangular n
    omega
  have hab : ‖a‖ ^ (2*(n+1)) * ‖b‖ ^ (n+1) = (‖a‖ ^ 2 * ‖b‖)^(n+1) := by
    rw [pow_mul, ← mul_pow]
  calc
    ‖((-1 : ℂ) ^ (n+1) * a ^ (2*(n+1)) * b ^ (n+1) *
        q ^ (n*(n+1)/2) * qPoch (1/b) q (n+1))‖
        = ‖a‖^(2*(n+1)) * ‖b‖^(n+1) * ‖q‖^(n*(n+1)/2) *
            ‖RNotes.Upstream.finiteQPoch (1/b) q (n+1)‖ := by
          simp only [qPoch_eq_finiteQPoch, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ = (‖a‖ ^ 2 * ‖b‖)^(n+1) * ‖q‖^(n*(n+1)/2) *
          ‖RNotes.Upstream.finiteQPoch (1/b) q (n+1)‖ := by
          rw [hab]
    _ = (‖a‖ ^ 2 * ‖b‖)^(n+1) * ‖q‖^(RNotesQseries.triangular n) *
          ‖RNotes.Upstream.finiteQPoch (1/b) q (n+1)‖ := by
          rw [htri]
    _ ≤ (‖a‖ ^ 2 * ‖b‖)^(n+1) * ‖q‖^(RNotesQseries.triangular n) * C := by
          exact mul_le_mul_of_nonneg_left (hC (n+1))
            (mul_nonneg (pow_nonneg hK _) (pow_nonneg (norm_nonneg q) _))
    _ = C * ((‖a‖ ^ 2 * ‖b‖) * ((‖a‖ ^ 2 * ‖b‖)^n *
          ‖q ^ RNotesQseries.triangular n‖)) := by
          rw [norm_pow]
          ring

/-- Summability of the even positive series. -/
lemma evenPositive_summable_363 (q a b : ℂ) (hq : ‖q‖ < 1)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧
      qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    Summable (fun n : ℕ =>
      ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) *
        (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) := by
  have hinf : RNotes.qPochhammerInfinity (b * (ch03FourthRoot q) ^ 2) q ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (b * (ch03FourthRoot q) ^ 2) q hq
    intro n
    rw [← qPoch_eq_finiteQPoch]
    exact (hfin n).2
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (b * (ch03FourthRoot q) ^ 2) q hq hinf
  have hK : 0 ≤ ‖a‖⁻¹ ^ 2 := sq_nonneg _
  have hmajor : Summable
      (fun n : ℕ => C * ((‖a‖⁻¹ ^ 2)^(n+1) *
        ‖q ^ RNotesQseries.triangular (n+1)‖)) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (‖a‖⁻¹ ^ 2)^n *
        ‖q ^ RNotesQseries.triangular n‖) 1).mpr
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        (‖a‖⁻¹ ^ 2) q hK hq)).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have htri : RNotesQseries.triangular (n+1) ≤ (n+1)^2 := by
    have h2 := RNotesQseries.two_mul_triangular (n+1)
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
    rw [h2]
    calc
      (n+1) * ((n+1)+1) = (n+1) * (n+2) := by ring
      _ ≤ (n+1) * (2*(n+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (n+1)^2 := by ring
  have haK : (‖a‖ ^ (2*(n+1)))⁻¹ = (‖a‖⁻¹ ^ 2)^(n+1) := by
    rw [show ‖a‖ ^ (2*(n+1)) = (‖a‖ ^ 2)^(n+1) by rw [pow_mul]]
    simp only [inv_pow]
  calc
    ‖q ^ ((n+1)^2) / (a^(2*(n+1)) * qPoch (b * (ch03FourthRoot q)^2) q (n+1))‖
        = ‖q‖^((n+1)^2) / (‖a‖^(2*(n+1)) *
            ‖RNotes.Upstream.finiteQPoch (b * (ch03FourthRoot q)^2) q (n+1)‖) := by
          simp only [qPoch_eq_finiteQPoch, norm_div, norm_mul, norm_pow]
    _ = (‖q‖^((n+1)^2) * (‖a‖^(2*(n+1)))⁻¹) *
          ‖(RNotes.Upstream.finiteQPoch (b * (ch03FourthRoot q)^2) q (n+1))⁻¹‖ := by
          rw [div_eq_mul_inv, mul_inv, ← norm_inv]; ring
    _ = (‖q‖^((n+1)^2) * (‖a‖⁻¹ ^ 2)^(n+1)) *
          ‖(RNotes.Upstream.finiteQPoch (b * (ch03FourthRoot q)^2) q (n+1))⁻¹‖ := by
          rw [haK]
    _ ≤ (‖q‖^(RNotesQseries.triangular (n+1)) * (‖a‖⁻¹ ^ 2)^(n+1)) * C := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (norm_nonneg q) hq.le htri) (pow_nonneg hK _)
          · exact hC (n+1)
          · exact norm_nonneg _
          · exact mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg hK _)
    _ = C * ((‖a‖⁻¹ ^ 2)^(n+1) * ‖q ^ RNotesQseries.triangular (n+1)‖) := by
          rw [norm_pow]; ring

/-- Summability of the even negative series. -/
lemma evenNegative_summable_363 (q a b : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) *
        ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n)))) := by
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
    ((ch03FourthRoot q) ^ 2 / b) q hq
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK : 0 ≤ ‖a‖ ^ 2 * ‖b‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hr : ‖ch03FourthRoot q‖ < 1 := norm_ch03FourthRoot_lt_one q hq
  have hmajor : Summable
      (fun n : ℕ => C * ((‖a‖ ^ 2 * ‖b‖)^n *
        ‖(ch03FourthRoot q) ^ (2*n^2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_doubleSquare
      (‖a‖ ^ 2 * ‖b‖) (ch03FourthRoot q) hK hr).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hab : ‖a‖ ^ (2*n) * ‖b‖ ^ n = (‖a‖ ^ 2 * ‖b‖)^n := by
    rw [pow_mul, ← mul_pow]
  calc
    ‖((-1 : ℂ) ^ n * a ^ (2*n) * b ^ n *
        (ch03FourthRoot q) ^ (2*n^2) * qPoch ((ch03FourthRoot q)^2 / b) q n)‖
        = ‖a‖^(2*n) * ‖b‖^n * ‖ch03FourthRoot q‖^(2*n^2) *
            ‖RNotes.Upstream.finiteQPoch ((ch03FourthRoot q)^2 / b) q n‖ := by
          simp only [qPoch_eq_finiteQPoch, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ = (‖a‖ ^ 2 * ‖b‖)^n * ‖ch03FourthRoot q‖^(2*n^2) *
          ‖RNotes.Upstream.finiteQPoch ((ch03FourthRoot q)^2 / b) q n‖ := by
          rw [hab]
    _ ≤ (‖a‖ ^ 2 * ‖b‖)^n * ‖ch03FourthRoot q‖^(2*n^2) * C := by
          exact mul_le_mul_of_nonneg_left (hC n)
            (mul_nonneg (pow_nonneg hK n) (pow_nonneg (norm_nonneg _) _))
    _ = C * ((‖a‖ ^ 2 * ‖b‖)^n * ‖(ch03FourthRoot q) ^ (2*n^2)‖) := by
          rw [norm_pow]; ring

/-- The Entry 3.6.3 identity. -/
lemma identity_363 (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧
      qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    ((∑' z : ℤ, ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) *
        (∑' m : ℕ, ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) *
          ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m))))) =
      (((qPochInf (b * q) q) *
          ((((ch03FourthRoot q) / a) *
            (∑' n : ℕ, ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n)))))) +
            (((ch03FourthRoot q) / a) *
              (∑' n : ℕ, ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) *
                (b ^ (n+1))) * (q ^ (n*(n+1)/2))) *
                (qPoch ((1 : ℂ) / b) q (n+1))))))) +
        ((qPochInf (b * ((ch03FourthRoot q) ^ (2))) q) *
          ((∑' n : ℕ, ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) *
              (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) +
            (∑' n : ℕ, ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) *
              ((ch03FourthRoot q) ^ (2*n^2))) *
              (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n))))))) := by
  have hrel := RNotes.PartII.Chapter03.Entry_3_6_3.relationToSource q (ch03FourthRoot q) a b hq
    (ch03FourthRoot_pow_four q) ha (literalRegular_363 q a b hb hfin)
  rw [RNotes.PartII.Chapter03.Entry_3_6_3.sourceStatement] at hrel
  have htheta : (∑' z : ℤ, ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceThetaSeries (ch03FourthRoot q) a := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceThetaSeries
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceThetaTerm
      RNotes.PartII.Chapter03.Entry_3_3_3.FTerm
    apply tsum_congr
    intro z
    ring
  have heuler : (∑' m : ℕ, ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) *
        ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m)))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEulerSeriesQ q (ch03FourthRoot q) a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceEulerSeriesQ
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEulerTermQ
    apply tsum_congr
    intro m
    rw [qPoch_eq_finiteQPoch]
  have hS1 : (∑' n : ℕ, ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n))))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddPositiveSeriesQ q a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddPositiveSeriesQ
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddPositiveTermQ
    apply tsum_congr
    intro n
    rw [qPoch_eq_finiteQPoch, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  have hS2 : (∑' n : ℕ, ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) *
        (b ^ (n+1))) * (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1)))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddNegativeSeriesQ q a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddNegativeSeriesQ
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceOddNegativeTermQ
    apply tsum_congr
    intro n
    have htri : RNotesQseries.triangular n = n * (n+1) / 2 := by
      have h2 := RNotesQseries.two_mul_triangular n
      omega
    rw [qPoch_eq_finiteQPoch, ← htri]
  have hS3 : (∑' n : ℕ, ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) *
        (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenPositiveSeriesQ q (ch03FourthRoot q) a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenPositiveSeriesQ
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenPositiveTermQ
    apply tsum_congr
    intro n
    rw [qPoch_eq_finiteQPoch, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  have hS4 : (∑' n : ℕ, ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) *
        ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n)))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenNegativeSeriesQ q (ch03FourthRoot q) a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenNegativeSeriesQ
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceEvenNegativeTermQ
    apply tsum_congr
    intro n
    rw [qPoch_eq_finiteQPoch]
  have hL : ((∑' z : ℤ, ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) *
        (∑' m : ℕ, ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) *
          ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m))))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceLeftQ q (ch03FourthRoot q) a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceLeftQ
    rw [htheta, heuler]
  have hR : (((qPochInf (b * q) q) *
          ((((ch03FourthRoot q) / a) *
            (∑' n : ℕ, ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n)))))) +
            (((ch03FourthRoot q) / a) *
              (∑' n : ℕ, ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) *
                (b ^ (n+1))) * (q ^ (n*(n+1)/2))) *
                (qPoch ((1 : ℂ) / b) q (n+1))))))) +
        ((qPochInf (b * ((ch03FourthRoot q) ^ (2))) q) *
          ((∑' n : ℕ, ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) *
              (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) +
            (∑' n : ℕ, ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) *
              ((ch03FourthRoot q) ^ (2*n^2))) *
              (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n))))))) =
      RNotes.PartII.Chapter03.Entry_3_6_3.sourceRightQ q (ch03FourthRoot q) a b := by
    unfold RNotes.PartII.Chapter03.Entry_3_6_3.sourceRightQ
    rw [qPochInf_eq_qPochhammerInfinity, qPochInf_eq_qPochhammerInfinity,
      hS1, hS2, hS3, hS4]
    rw [div_eq_mul_inv]
    ring
  rw [hL, hR]
  exact hrel

end

end RamanujanLostNotebook.PartII


