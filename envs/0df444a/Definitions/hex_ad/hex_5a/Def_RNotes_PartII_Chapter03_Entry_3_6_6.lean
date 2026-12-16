-- Prove2me | Definitions.hex_ad.hex_5a.Def_RNotes_PartII_Chapter03_Entry_3_6_6
-- name    : RNotes_PartII_Chapter03_Entry_3_6_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:50:26.693121+00:00
-- url     : https://prove2.me/theorems/ad5ac49e-910f-55ef-9ce7-30a9d5f3f561
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_6
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 96 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_6 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_eb.Def_RNotes_PartII_Chapter03_Entry_3_6_5
import Definitions.hex_bd.hex_e4.Def_RNotes_PartI_Chapter12_Entry_12_2_2_NegI
import Definitions.hex_c4.hex_00.Def_RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite
import Definitions.hex_44.hex_08.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonILimit
import Definitions.hex_51.hex_70.Def_RNotes_PartII_Chapter03_Entry_3_6_6_SourceAlgebra

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.6.6

Andrews--Berndt, Part II, Entry 3.6.6, printed pages 78--79, records

```text
  sum n>=0, (-q;q^2)_n q^(n^2) / (-q^4;q^4)_n
    = (1/2) sum n>=0,
        (-1)^n (q;q^2)_n q^(n^2) / ((-q^2;q^2)_n)^2
      + (1/2) phi(q)^2 / psi(q).
```

The source derives the first series from Part I Entry 12.3.4 and the first
right series from Part I Entry 12.2.1.  Its last comparison invokes Bailey's
`2psi2` transformation and explicitly assumes that `q` is real; a faithful
complex-disk proof must also justify the resulting analytic extension.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6

open RNotes
open Filter
open scoped Topology BigOperators

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n

noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

theorem sourceWatsonUnilateralSeries_eq_leftSeries (q : ℂ) :
    Entry_3_6_6.WatsonI.negSpecializedUnilateralSeries q = leftSeries q := by
  rfl

theorem sourceWatsonIdentity
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        ((1 + Complex.I) * Entry_3_6_6.WatsonI.iBilateralSeries (-q)) =
      leftSeries q := by
  simpa only [sourceWatsonUnilateralSeries_eq_leftSeries] using
    Entry_3_6_6.WatsonI.entry_12_2_1_neg_q_i q hq0 hq

noncomputable def firstRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n ^ 2

noncomputable def firstRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm q n

noncomputable def sourceRhs (q : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * firstRightSeries q +
    (2 : ℂ)⁻¹ *
      (Entry_3_6_4.phi q ^ 2 / PartII.Chapter01.Entry_1_6_6.psi q)

noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = sourceRhs q

theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem norm_four_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

theorem leftDenominator_ne_zero
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n ≠ 0 := by
  apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · simpa using norm_four_lt_one q hq
  · exact norm_four_lt_one q hq

theorem firstRightDenominator_ne_zero
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n ≠ 0 := by
  apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · simpa using norm_sq_lt_one q hq
  · exact norm_sq_lt_one q hq

theorem psi_ne_zero (q : ℂ) (hq : chapterDomain q) :
    PartII.Chapter01.Entry_1_6_6.psi q ≠ 0 := by
  rw [PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  exact mul_ne_zero
    (eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq)

private theorem quadraticWeight_eq_thetaNatTerm (q : ℂ) (n : ℕ) :
    q ^ (n ^ 2) = thetaNatTerm q (q ^ 2) n := by
  simpa using Entry_3_4_1.quadraticWeight_eq_thetaNatTerm 1 q n

theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q) (q ^ 2) (norm_sq_lt_one q hq)
  have hdenInf : qPochhammerInfinity (-q ^ 4) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 4) (q ^ 4) (by simpa using norm_four_lt_one q hq)
        (norm_four_lt_one q hq)
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q ^ 4) (q ^ 4) (norm_four_lt_one q hq) hdenInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-q) (q ^ 2) 0)).trans (hC₁ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖) :=
    (summable_thetaNatTerm q (q ^ 2) (norm_sq_lt_one q hq)).norm.mul_left
      (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul,
    quadraticWeight_eq_thetaNatTerm]
  calc
    ‖Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
          ‖thetaNatTerm q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n)⁻¹‖ =
        (‖Upstream.finiteQPoch (-q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n)⁻¹‖) *
            ‖thetaNatTerm q (q ^ 2) n‖ := by ring
    _ ≤ (C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) n‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _) hC₁0)
        (norm_nonneg _)

theorem firstRightTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (firstRightTerm q) := by
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) (norm_sq_lt_one q hq)
  have hdenInf : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using norm_sq_lt_one q hq)
        (norm_sq_lt_one q hq)
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q ^ 2) (q ^ 2) (norm_sq_lt_one q hq) hdenInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂ ^ 2) * ‖thetaNatTerm q (q ^ 2) n‖) :=
    (summable_thetaNatTerm q (q ^ 2) (norm_sq_lt_one q hq)).norm.mul_left
      (C₁ * C₂ ^ 2)
  apply hmajor.of_norm_bounded
  intro n
  rw [firstRightTerm, div_eq_mul_inv, ← inv_pow, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul,
    quadraticWeight_eq_thetaNatTerm]
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖thetaNatTerm q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n)⁻¹ ^ 2‖ =
        ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖thetaNatTerm q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n)⁻¹‖ ^ 2 := by
            rw [norm_pow]
    _ =
        (‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n)⁻¹‖ ^ 2) *
            ‖thetaNatTerm q (q ^ 2) n‖ := by ring
    _ ≤ (C₁ * C₂ ^ 2) * ‖thetaNatTerm q (q ^ 2) n‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₁ n) (by
          gcongr
          exact hC₂ n) (sq_nonneg _) hC₁0)
        (norm_nonneg _)

@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · norm_num [leftTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hpow : (0 : ℂ) ^ (n ^ 2) = 0 := zero_pow (by positivity)
    rw [leftTerm, hpow]
    ring

@[simp] theorem firstRightSeries_zero : firstRightSeries 0 = 1 := by
  rw [firstRightSeries, tsum_eq_single 0]
  · norm_num [firstRightTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hpow : (0 : ℂ) ^ (n ^ 2) = 0 := zero_pow (by positivity)
    rw [firstRightTerm, hpow]
    ring

theorem statement_zero : statement 0 := by
  rw [statement, leftSeries_zero, sourceRhs, firstRightSeries_zero,
    Entry_3_6_4.phi_zero]
  have hpsi : PartII.Chapter01.Entry_1_6_6.psi 0 = 1 :=
    Entry_3_6_4.psi_zero
  rw [hpsi]
  norm_num

theorem productTerm_eq_phi_sq_div_psi
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (q ^ 2) * Entry_3_6_4.phi q /
        qPochhammerInfinity (-q ^ 2) (q ^ 2) =
      Entry_3_6_4.phi q ^ 2 /
        PartII.Chapter01.Entry_1_6_6.psi q := by
  by_cases hq0 : q = 0
  · subst q
    rw [Entry_3_6_4.phi_zero]
    have hpsi : PartII.Chapter01.Entry_1_6_6.psi 0 = 1 :=
      Entry_3_6_4.psi_zero
    rw [hpsi]
    simp [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · have hq2 := norm_sq_lt_one q hq
    have hphi := ramanujanTheta_eq_thetaProduct q q hq0 hq0 (by
      simpa [pow_two] using hq2)
    have hphi' :
        Entry_3_6_4.phi q =
          qPochhammerInfinity (-q) (q ^ 2) ^ 2 *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      simpa [Entry_3_6_4.phi, ramanujanThetaProduct, pow_two] using hphi
    have hpsi := PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq
    have hsplit := qPochhammerInfinity_even_odd (-q) q hq
    have hsplit' :
        qPochhammerInfinity (-q) q =
          qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
      convert hsplit using 1 <;> (try rfl) <;> ring_nf
    have hA := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
    have hB := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
    have hC := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
    rw [hphi', hpsi, hsplit']
    field_simp [hA, hB, hC]

theorem searsReduction
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-Complex.I * q ^ 2) (q ^ 2) * leftSeries q =
      qPochhammerInfinity (Complex.I * q) (q ^ 2) *
        Entry_3_6_6_Sears.transformedSeries q := by
  have h := Entry_3_6_6_Sears.searsReduction q hq hq0
  simpa [Entry_3_6_6_Sears.chapterDomain,
    Entry_3_6_6_Sears.leftSeries, Entry_3_6_6_Sears.leftTerm,
    leftSeries, leftTerm] using h

noncomputable def watsonBilateralTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (2 * n ^ 2 + n) / (1 + q ^ (2 * n))

noncomputable def watsonBilateralSeries (q : ℂ) : ℂ :=
  ∑' n : ℤ, watsonBilateralTerm q n

theorem watsonBilateralTerm_natCast (q : ℂ) (n : ℕ) :
    watsonBilateralTerm q (n : ℤ) =
      Watson.lambertPositiveTerm q n := by
  unfold watsonBilateralTerm Watson.lambertPositiveTerm
  have hnum : 2 * (n : ℤ) ^ 2 + (n : ℤ) =
      ((2 * n ^ 2 + n : ℕ) : ℤ) := by norm_num
  have hden : 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]
  congr 2
  rw [← pow_mul]

theorem watsonBilateralTerm_neg_natCast
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    watsonBilateralTerm q (-(n : ℤ)) =
      Watson.lambertPositiveTerm q n := by
  unfold watsonBilateralTerm Watson.lambertPositiveTerm
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
  rw [show 2 * (-(n : ℤ)) ^ 2 + (-(n : ℤ)) =
      2 * (n : ℤ) ^ 2 - n by ring,
    show 2 * (-(n : ℤ)) = -(2 * (n : ℤ)) by ring,
    ← zpow_natCast q (2 * n ^ 2 + n),
    ← zpow_natCast q (2 * n), zpow_neg]
  have hqpow : q ^ (2 * (n : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  field_simp [hqpow]
  congr 1
  rw [← zpow_add₀ hq0]
  congr 1
  norm_num
  ring
  rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by norm_num,
    zpow_natCast]
  ring

theorem watsonBilateralTerm_summable
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (watsonBilateralTerm q) := by
  have hpositive := Watson.lambertPositiveTerm_summable q hq
  have hnegative : Summable
      (fun n : ℕ => Watson.lambertPositiveTerm q (n + 1)) :=
    (summable_nat_add_iff 1).2 hpositive
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (Watson.lambertPositiveTerm q)
      (fun n => Watson.lambertPositiveTerm q (n + 1))) :=
    hpositive.int_rec hnegative
  apply hrec.congr
  intro z
  cases z with
  | ofNat n => exact (watsonBilateralTerm_natCast q n).symm
  | negSucc n =>
      first | exact (watsonBilateralTerm_neg_natCast q hq0 (n + 1)).symm
            | (have hsimpa_aux := (watsonBilateralTerm_neg_natCast q hq0 (n + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (watsonBilateralTerm_neg_natCast q hq0 (n + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (watsonBilateralTerm_neg_natCast q hq0 (n + 1)).symm)
            | simpa only [Int.negSucc_eq] using (watsonBilateralTerm_neg_natCast q hq0 (n + 1)).symm

theorem watsonBilateralSeries_eq_positive
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    watsonBilateralSeries q =
      1 / 2 + 2 *
        (∑' m : ℕ, Watson.lambertPositiveTerm q (m + 1)) := by
  have hpositive := Watson.lambertPositiveTerm_summable q hq
  have hnegative : Summable
      (fun n : ℕ => Watson.lambertPositiveTerm q (n + 1)) :=
    (summable_nat_add_iff 1).2 hpositive
  have hterms : watsonBilateralTerm q =
      Int.rec (motive := fun _ => ℂ) (Watson.lambertPositiveTerm q)
        (fun n => Watson.lambertPositiveTerm q (n + 1)) := by
    funext z
    cases z with
    | ofNat n => exact watsonBilateralTerm_natCast q n
    | negSucc n =>
        first | exact watsonBilateralTerm_neg_natCast q hq0 (n + 1)
              | (have hsimpa_aux := watsonBilateralTerm_neg_natCast q hq0 (n + 1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := watsonBilateralTerm_neg_natCast q hq0 (n + 1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using watsonBilateralTerm_neg_natCast q hq0 (n + 1))
              | simpa only [Int.negSucc_eq] using watsonBilateralTerm_neg_natCast q hq0 (n + 1)
  unfold watsonBilateralSeries
  rw [hterms, tsum_int_rec hpositive hnegative, hpositive.tsum_eq_zero_add]
  have hzero : Watson.lambertPositiveTerm q 0 = 1 / 2 := by
    norm_num [Watson.lambertPositiveTerm]
  rw [hzero]
  ring

theorem mockInfiniteSeries_eq_firstRightSeries (q : ℂ) :
    (∑' k : ℕ, Watson.mockInfiniteTerm q k) = firstRightSeries q := by
  unfold firstRightSeries
  apply tsum_congr
  intro k
  rfl

theorem equation_3_6_13
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
        watsonBilateralSeries q =
      (2 : ℂ)⁻¹ * firstRightSeries q := by
  have hE : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq)
  have hP : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      q (q ^ 2) hq (norm_sq_lt_one q hq)
  have hlimit := Watson.watsonLimitIdentity q hq0 hq
  rw [mockInfiniteSeries_eq_firstRightSeries] at hlimit
  have hbilateral := watsonBilateralSeries_eq_positive q hq hq0
  field_simp [hE, hP]
  field_simp [hE, hP] at hlimit
  rw [hbilateral]
  linear_combination hlimit

/-! ## A complex-algebraic replacement for the real-part step -/

theorem rightExtendedTerm_swap_bc (a b c q : ℂ) (n : ℕ) :
    Chapter02.Entry_2_2_3.rightExtendedTerm a b c q n =
      Chapter02.Entry_2_2_3.rightExtendedTerm a c b q n := by
  unfold Chapter02.Entry_2_2_3.rightExtendedTerm
    Chapter02.Entry_2_2_3.rightNumerator
  rw [mul_comm b c]
  ring

theorem rightExtendedSeries_swap_bc (a b c q : ℂ) :
    Chapter02.Entry_2_2_3.rightExtendedSeries a b c q =
      Chapter02.Entry_2_2_3.rightExtendedSeries a c b q := by
  unfold Chapter02.Entry_2_2_3.rightExtendedSeries
  apply tsum_congr
  exact rightExtendedTerm_swap_bc a b c q

theorem semiNormalization_swap (a b q : ℂ) (m : ℕ) :
    Entry_3_4_7.semiNormalization a b q m =
      Entry_3_4_7.semiNormalization b a q m := by
  unfold Entry_3_4_7.semiNormalization
  rw [mul_comm a b]
  ring

theorem semiAlpha_swap (a b q : ℂ) (m : ℕ) :
    Entry_3_4_7.semiAlpha a b q m =
      Entry_3_4_7.semiAlpha b a q m := by
  unfold Entry_3_4_7.semiAlpha
  rw [mul_comm a b]

theorem semiLeftExtended_swap (a b q : ℂ) (m : ℕ) :
    Entry_3_4_7.semiLeftExtended a b q m =
      Entry_3_4_7.semiLeftExtended b a q m := by
  unfold Entry_3_4_7.semiLeftExtended
  rw [semiNormalization_swap a b q m, semiAlpha_swap a b q m]
  exact congrArg (fun z => Entry_3_4_7.semiNormalization b a q m * z)
    (rightExtendedSeries_swap_bc
      (Entry_3_4_7.semiAlpha b a q m)
      (Entry_3_4_7.semiBeta b q m)
      (Entry_3_4_7.semiGamma a q m) q)

theorem bilateralSeries_swap
    {a b q : ℂ}
    (hab : Entry_3_4_7.printedDomain a b q)
    (hba : Entry_3_4_7.printedDomain b a q)
    (hdenab : Entry_3_4_7.DenominatorAdmissible a b q)
    (hdenba : Entry_3_4_7.DenominatorAdmissible b a q)
    (hq0 : q ≠ 0) :
    (1 + a) *
        (Entry_3_4_7.firstSeries a b q + Entry_3_4_7.secondSeries a b q) =
      (1 + b) *
        (Entry_3_4_7.firstSeries b a q + Entry_3_4_7.secondSeries b a q) := by
  have habLimit := Entry_3_4_7.tendsto_semiLeftExtended hab hdenab hq0
  have hbaLimit := Entry_3_4_7.tendsto_semiLeftExtended hba hdenba hq0
  apply tendsto_nhds_unique habLimit
  apply hbaLimit.congr'
  exact Eventually.of_forall fun m => (semiLeftExtended_swap a b q m).symm

private theorem one_add_unit_mul_pow_ne_zero
    (u q : ℂ) (hu : ‖u‖ = 1) (hu0 : 1 + u ≠ 0)
    (hq : chapterDomain q) (n : ℕ) :
    1 + u * q ^ n ≠ 0 := by
  cases n with
  | zero => simpa using hu0
  | succ n =>
      intro hzero
      have heq : u * q ^ (n + 1) = -1 := by linear_combination hzero
      have hnorm := congrArg norm heq
      rw [norm_mul, hu, one_mul, norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖q‖ ^ (n + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith

theorem denominatorAdmissible_I_one
    (q : ℂ) (hq : chapterDomain q) :
    Entry_3_4_7.DenominatorAdmissible Complex.I 1 q := by
  have hplusI : 1 + Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  have hminusI : 1 + -Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    have hparam : -1 / Complex.I = Complex.I := by
      rw [div_eq_mul_inv, Complex.inv_I]
      ring
    rw [hparam]
    simpa [sub_eq_add_neg, neg_mul] using
      one_add_unit_mul_pow_ne_zero (-Complex.I) q
        (by simp) hminusI hq k
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    simpa [pow_succ, sub_eq_add_neg, mul_comm] using
      one_add_unit_mul_pow_ne_zero 1 q (by norm_num) (by norm_num) hq (k + 1)
  · intro n
    exact one_add_unit_mul_pow_ne_zero Complex.I q
      (by simp) hplusI hq n
  · intro n
    have h := one_add_unit_mul_pow_ne_zero (-Complex.I) q
      (by simp) hminusI hq (n + 1)
    convert h using 1 <;> (try rfl) <;> rw [div_eq_mul_inv, Complex.inv_I] <;> ring
  · simpa using qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq

theorem denominatorAdmissible_one_I
    (q : ℂ) (hq : chapterDomain q) :
    Entry_3_4_7.DenominatorAdmissible 1 Complex.I q := by
  have hminusI : 1 + -Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    simpa [sub_eq_add_neg] using
      one_add_unit_mul_pow_ne_zero 1 q (by norm_num) (by norm_num) hq k
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    have h := one_add_unit_mul_pow_ne_zero (-Complex.I) q
      (by simp) hminusI hq (k + 1)
    convert h using 1 <;> (try rfl) <;>
      rw [pow_succ, div_eq_mul_inv, Complex.inv_I] <;> ring
  · intro n
    exact one_add_unit_mul_pow_ne_zero 1 q
      (by norm_num) (by norm_num) hq n
  · intro n
    simpa using one_add_unit_mul_pow_ne_zero 1 q
      (by norm_num) (by norm_num) hq (n + 1)
  · have hparam : -q / Complex.I = Complex.I * q := by
      rw [div_eq_mul_inv, Complex.inv_I]
      ring
    rw [hparam]
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq
    · exact hq

theorem denominatorAdmissible_negI_one
    (q : ℂ) (hq : chapterDomain q) :
    Entry_3_4_7.DenominatorAdmissible (-Complex.I) 1 q := by
  have hplusI : 1 + Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  have hminusI : 1 + -Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    have hparam : -1 / (-Complex.I) = -Complex.I := by
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
      ring
    rw [hparam]
    simpa [sub_eq_add_neg, neg_mul] using
      one_add_unit_mul_pow_ne_zero Complex.I q
        (by simp) hplusI hq k
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    simpa [pow_succ, sub_eq_add_neg, mul_comm] using
      one_add_unit_mul_pow_ne_zero 1 q (by norm_num) (by norm_num) hq (k + 1)
  · intro n
    exact one_add_unit_mul_pow_ne_zero (-Complex.I) q
      (by simp) hminusI hq n
  · intro n
    have h := one_add_unit_mul_pow_ne_zero Complex.I q
      (by simp) hplusI hq (n + 1)
    convert h using 1 <;> (try rfl) <;>
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I] <;> ring
  · simpa using qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq

theorem denominatorAdmissible_one_negI
    (q : ℂ) (hq : chapterDomain q) :
    Entry_3_4_7.DenominatorAdmissible 1 (-Complex.I) q := by
  have hplusI : 1 + Complex.I ≠ 0 := by
    intro hzero
    have hreal := congrArg Complex.re hzero
    norm_num at hreal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    simpa [sub_eq_add_neg] using
      one_add_unit_mul_pow_ne_zero 1 q (by norm_num) (by norm_num) hq k
  · intro n
    apply finiteQPoch_ne_zero_of_factors
    intro k
    rw [qPochhammerFactor]
    have h := one_add_unit_mul_pow_ne_zero Complex.I q
      (by simp) hplusI hq (k + 1)
    convert h using 1 <;> (try rfl) <;>
      rw [pow_succ, div_eq_mul_inv, inv_neg, Complex.inv_I] <;> ring
  · intro n
    exact one_add_unit_mul_pow_ne_zero 1 q
      (by norm_num) (by norm_num) hq n
  · intro n
    simpa using one_add_unit_mul_pow_ne_zero 1 q
      (by norm_num) (by norm_num) hq (n + 1)
  · have hparam : -q / (-Complex.I) = -Complex.I * q := by
      rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
      ring
    rw [hparam]
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq
    · exact hq

noncomputable def lambertSeries (a b q : ℂ) : ℂ :=
  Entry_3_4_7.firstLambertSeries a b q +
    Entry_3_4_7.secondLambertSeries a b q

noncomputable def bilateralLambertTerm (a b q : ℂ) (n : ℤ) : ℂ :=
  b ^ n * q ^ thetaForwardExponent n / (1 + a * q ^ n)

noncomputable def bilateralLambertSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℤ, bilateralLambertTerm a b q n

theorem bilateralLambertTerm_natCast (a b q : ℂ) (n : ℕ) :
    bilateralLambertTerm a b q (n : ℤ) =
      Entry_3_4_7.firstLambertTerm a b q n := by
  unfold bilateralLambertTerm Entry_3_4_7.firstLambertTerm
  simp only [zpow_natCast, thetaForwardExponent_natCast]
  rfl

theorem bilateralLambertTerm_negSucc
    {a b q : ℂ} (h : Entry_3_4_7.printedDomain a b q)
    (hden : Entry_3_4_7.DenominatorAdmissible a b q)
    (hq0 : q ≠ 0) (m : ℕ) :
    bilateralLambertTerm a b q (Int.negSucc m) =
      Entry_3_4_7.secondLambertTerm a b q m := by
  have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hbpow : b ^ (m + 1) ≠ 0 := pow_ne_zero _ h.2.2
  have hden' : 1 + q ^ (m + 1) / a ≠ 0 := hden.2.2.2.1 m
  have haqp : a + q ^ (m + 1) ≠ 0 := by
    have heq : a + q ^ (m + 1) = a * (1 + q ^ (m + 1) / a) := by
      field_simp [h.2.1]
    rw [heq]
    exact mul_ne_zero h.2.1 hden'
  have hqpa : q ^ (m + 1) + a ≠ 0 := by
    simpa [add_comm] using haqp
  have hexponent :
      (m + 1) * (m + 1 - 1) / 2 + (m + 1) =
        RNotesQseries.triangular (m + 1) := by
    calc
      (m + 1) * (m + 1 - 1) / 2 + (m + 1) =
          Nat.choose (m + 1) 2 + (m + 1) := by
        rw [Nat.choose_two_right]
      _ = RNotesQseries.triangular (m + 1) :=
        (RNotes.forward_triangular_eq_choose_add (m + 1)).symm
  rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
  unfold bilateralLambertTerm Entry_3_4_7.secondLambertTerm
  rw [thetaForwardExponent_neg_natCast]
  simp only [zpow_neg, zpow_natCast]
  field_simp [hqpow, hbpow, hden']
  rw [← pow_add, hexponent]
  field_simp [h.2.1, h.2.2]
  have hbscalar : b ^ (m + 1) * (1 / b) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    field_simp [h.2.2]
    simp
  rw [show b ^ (m + 1) * (q ^ (m + 1) + a) * (1 / b) ^ (m + 1) =
      (q ^ (m + 1) + a) *
        (b ^ (m + 1) * (1 / b) ^ (m + 1)) by ring, hbscalar]
  ring

theorem bilateralLambertTerm_summable
    {a b q : ℂ} (h : Entry_3_4_7.printedDomain a b q)
    (hden : Entry_3_4_7.DenominatorAdmissible a b q)
    (hq0 : q ≠ 0) :
    Summable (bilateralLambertTerm a b q) := by
  have hfirst := Entry_3_4_7.firstLambertTerm_summable h
  have hsecond := Entry_3_4_7.secondLambertTerm_summable h
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (Entry_3_4_7.firstLambertTerm a b q)
      (Entry_3_4_7.secondLambertTerm a b q)) :=
    hfirst.int_rec hsecond
  apply hrec.congr
  intro n
  cases n with
  | ofNat k => exact (bilateralLambertTerm_natCast a b q k).symm
  | negSucc k => exact (bilateralLambertTerm_negSucc h hden hq0 k).symm

theorem lambertSeries_eq_bilateral
    {a b q : ℂ} (h : Entry_3_4_7.printedDomain a b q)
    (hden : Entry_3_4_7.DenominatorAdmissible a b q)
    (hq0 : q ≠ 0) :
    lambertSeries a b q = bilateralLambertSeries a b q := by
  have hfirst := Entry_3_4_7.firstLambertTerm_summable h
  have hsecond := Entry_3_4_7.secondLambertTerm_summable h
  have hterms : bilateralLambertTerm a b q =
      Int.rec (motive := fun _ => ℂ)
        (Entry_3_4_7.firstLambertTerm a b q)
        (Entry_3_4_7.secondLambertTerm a b q) := by
    funext n
    cases n with
    | ofNat k => exact bilateralLambertTerm_natCast a b q k
    | negSucc k => exact bilateralLambertTerm_negSucc h hden hq0 k
  unfold lambertSeries bilateralLambertSeries
    Entry_3_4_7.firstLambertSeries Entry_3_4_7.secondLambertSeries
  rw [hterms, tsum_int_rec hfirst hsecond]

theorem baileyLambertTransformation
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (1 + Complex.I) * lambertSeries Complex.I 1 q =
      2 * qPochhammerInfinity (-q) q ^ 2 /
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
        lambertSeries 1 Complex.I q := by
  have hI1Domain : Entry_3_4_7.printedDomain Complex.I 1 q := by
    exact ⟨hq, by norm_num, by norm_num⟩
  have h1IDomain : Entry_3_4_7.printedDomain 1 Complex.I q := by
    exact ⟨hq, by norm_num, by norm_num⟩
  have hI1 := Entry_3_4_7.regularLocusIdentity hI1Domain
    (denominatorAdmissible_I_one q hq)
  have h1I := Entry_3_4_7.regularLocusIdentity h1IDomain
    (denominatorAdmissible_one_I q hq)
  have hswap := bilateralSeries_swap hI1Domain h1IDomain
    (denominatorAdmissible_I_one q hq)
    (denominatorAdmissible_one_I q hq) hq0
  rw [Entry_3_4_7.statement] at hI1 h1I
  rw [hI1, h1I] at hswap
  have hparam : -q / Complex.I = Complex.I * q := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have hpair := qPochhammerInfinity_mul_neg (Complex.I * q) q hq
  have hsquare : (Complex.I * q) ^ 2 = -q ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hsquare] at hpair
  have hpair' :
      qPochhammerInfinity (-Complex.I * q) q *
          qPochhammerInfinity (Complex.I * q) q =
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    rw [mul_comm]
    simpa [neg_mul] using hpair
  have heuler := eulerPochhammerInfinity_ne_zero q hq
  have hminus := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have hplusI := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (Complex.I * q) q (by first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq ) hq
  have hminusI := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-Complex.I * q) q (by first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq ) hq
  have hminusI' : qPochhammerInfinity (-(Complex.I * q)) q ≠ 0 := by
    simpa [neg_mul] using hminusI
  have hpair0 : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 := by
    rw [← hpair']
    exact mul_ne_zero hminusI hplusI
  simp only [lambertSeries]
  rw [Entry_3_4_7.sourcePrefactor, Entry_3_4_7.sourcePrefactor,
    hparam] at hswap
  norm_num at hswap
  field_simp [heuler, hminus, hplusI, hminusI, hminusI', hpair0] at hswap ⊢
  calc
    (1 + Complex.I) *
          (Entry_3_4_7.firstLambertSeries Complex.I 1 q +
            Entry_3_4_7.secondLambertSeries Complex.I 1 q) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) =
      (1 + Complex.I) * qPochhammerInfinity (-Complex.I * q) q *
          (Entry_3_4_7.firstLambertSeries Complex.I 1 q +
            Entry_3_4_7.secondLambertSeries Complex.I 1 q) *
        qPochhammerInfinity (Complex.I * q) q := by rw [← hpair']; ring
    _ = qPochhammerInfinity (-q) q ^ 2 * 2 *
        (Entry_3_4_7.firstLambertSeries 1 Complex.I q +
          Entry_3_4_7.secondLambertSeries 1 Complex.I q) := by
      simpa only [neg_mul] using hswap

theorem baileyLambertTransformation_negI
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (1 - Complex.I) * lambertSeries (-Complex.I) 1 q =
      2 * qPochhammerInfinity (-q) q ^ 2 /
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
        lambertSeries 1 (-Complex.I) q := by
  have hI1Domain : Entry_3_4_7.printedDomain (-Complex.I) 1 q := by
    exact ⟨hq, by norm_num, by norm_num⟩
  have h1IDomain : Entry_3_4_7.printedDomain 1 (-Complex.I) q := by
    exact ⟨hq, by norm_num, by norm_num⟩
  have hI1 := Entry_3_4_7.regularLocusIdentity hI1Domain
    (denominatorAdmissible_negI_one q hq)
  have h1I := Entry_3_4_7.regularLocusIdentity h1IDomain
    (denominatorAdmissible_one_negI q hq)
  have hswap := bilateralSeries_swap hI1Domain h1IDomain
    (denominatorAdmissible_negI_one q hq)
    (denominatorAdmissible_one_negI q hq) hq0
  rw [Entry_3_4_7.statement] at hI1 h1I
  rw [hI1, h1I] at hswap
  have hparam : -q / (-Complex.I) = -Complex.I * q := by
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  have hpair := qPochhammerInfinity_mul_neg (Complex.I * q) q hq
  have hsquare : (Complex.I * q) ^ 2 = -q ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hsquare] at hpair
  have hpair' :
      qPochhammerInfinity (-Complex.I * q) q *
          qPochhammerInfinity (Complex.I * q) q =
        qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    rw [mul_comm]
    simpa [neg_mul] using hpair
  have heuler := eulerPochhammerInfinity_ne_zero q hq
  have hminus := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have hplusI := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (Complex.I * q) q (by first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq ) hq
  have hminusI := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-Complex.I * q) q (by first | exact hq | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [norm_mul, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta norm_mul; simpa [norm_mul, chapterDomain] using hq) | (delta chapterDomain; simpa [norm_mul, chapterDomain] using hq) | simpa [norm_mul, chapterDomain] using hq ) hq
  have hminusI' : qPochhammerInfinity (-(Complex.I * q)) q ≠ 0 := by
    simpa [neg_mul] using hminusI
  have hpair0 : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 := by
    rw [← hpair']
    exact mul_ne_zero hminusI hplusI
  simp only [lambertSeries]
  rw [Entry_3_4_7.sourcePrefactor, Entry_3_4_7.sourcePrefactor,
    hparam] at hswap
  norm_num at hswap
  have hnegIq : -(Complex.I * q) = -Complex.I * q := by ring
  rw [hnegIq] at hswap
  field_simp [heuler, hminus, hplusI, hminusI, hminusI', hpair0] at hswap ⊢
  calc
    (Entry_3_4_7.firstLambertSeries (-Complex.I) 1 q +
          Entry_3_4_7.secondLambertSeries (-Complex.I) 1 q) *
        (1 - Complex.I) *
        qPochhammerInfinity (-q ^ 2) (q ^ 2) =
      (1 - Complex.I) * qPochhammerInfinity (Complex.I * q) q *
          (Entry_3_4_7.firstLambertSeries (-Complex.I) 1 q +
            Entry_3_4_7.secondLambertSeries (-Complex.I) 1 q) *
        qPochhammerInfinity (-Complex.I * q) q := by rw [← hpair']; ring
    _ = qPochhammerInfinity (-q) q ^ 2 * 2 *
        (Entry_3_4_7.firstLambertSeries 1 (-Complex.I) q +
          Entry_3_4_7.secondLambertSeries 1 (-Complex.I) q) := by
      first | exact hswap | (have hsimpa_aux := hswap; simp only [neg_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hswap; simp only [neg_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta neg_mul; simpa only [neg_mul] using hswap) | simpa only [neg_mul] using hswap

noncomputable def baileyFactor (q : ℂ) : ℂ :=
  qPochhammerInfinity (-q) q ^ 2 /
    qPochhammerInfinity (-q ^ 2) (q ^ 2)

theorem baileyPolarized
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (lambertSeries Complex.I 1 q + lambertSeries (-Complex.I) 1 q) / 2 =
      baileyFactor q *
        (((1 - Complex.I) * lambertSeries 1 Complex.I q +
          (1 + Complex.I) * lambertSeries 1 (-Complex.I) q) / 2) := by
  have hplus := baileyLambertTransformation q hq hq0
  have hminus := baileyLambertTransformation_negI q hq hq0
  have hplus' :
      lambertSeries Complex.I 1 q =
        baileyFactor q * (1 - Complex.I) *
          lambertSeries 1 Complex.I q := by
    calc
      lambertSeries Complex.I 1 q =
          ((1 - Complex.I) / 2 * (1 + Complex.I)) *
            lambertSeries Complex.I 1 q := by
              rw [show (1 - Complex.I) / 2 * (1 + Complex.I) = 1 by
                calc
                  (1 - Complex.I) / 2 * (1 + Complex.I) =
                      (1 - Complex.I ^ 2) / 2 := by ring
                  _ = 1 := by
                    rw [show Complex.I ^ 2 = (-1 : ℂ) by simp]
                    ring, one_mul]
      _ = (1 - Complex.I) / 2 *
          ((1 + Complex.I) * lambertSeries Complex.I 1 q) := by ring
      _ = (1 - Complex.I) / 2 *
          (2 * baileyFactor q * lambertSeries 1 Complex.I q) := by
            rw [hplus]
            simp only [baileyFactor]
            ring
      _ = baileyFactor q * (1 - Complex.I) *
          lambertSeries 1 Complex.I q := by ring
  have hminus' :
      lambertSeries (-Complex.I) 1 q =
        baileyFactor q * (1 + Complex.I) *
          lambertSeries 1 (-Complex.I) q := by
    calc
      lambertSeries (-Complex.I) 1 q =
          ((1 + Complex.I) / 2 * (1 - Complex.I)) *
            lambertSeries (-Complex.I) 1 q := by
              rw [show (1 + Complex.I) / 2 * (1 - Complex.I) = 1 by
                calc
                  (1 + Complex.I) / 2 * (1 - Complex.I) =
                      (1 - Complex.I ^ 2) / 2 := by ring
                  _ = 1 := by
                    rw [show Complex.I ^ 2 = (-1 : ℂ) by simp]
                    ring, one_mul]
      _ = (1 + Complex.I) / 2 *
          ((1 - Complex.I) * lambertSeries (-Complex.I) 1 q) := by ring
      _ = (1 + Complex.I) / 2 *
          (2 * baileyFactor q * lambertSeries 1 (-Complex.I) q) := by
            rw [hminus]
            simp only [baileyFactor]
            ring
      _ = baileyFactor q * (1 + Complex.I) *
          lambertSeries 1 (-Complex.I) q := by ring
  rw [hplus', hminus']
  ring

noncomputable def projectedLeftFirstTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n / (1 + q ^ (2 * n))

noncomputable def projectedLeftSecondTerm (q : ℂ) (m : ℕ) : ℂ :=
  q ^ (RNotesQseries.triangular (m + 1) + (m + 1)) /
    (1 + q ^ (2 * (m + 1)))

noncomputable def projectedLeftSeries (q : ℂ) : ℂ :=
  (∑' n : ℕ, projectedLeftFirstTerm q n) +
    ∑' m : ℕ, projectedLeftSecondTerm q m

theorem leftAverage_firstTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (Entry_3_4_7.firstLambertTerm Complex.I 1 q n +
      Entry_3_4_7.firstLambertTerm (-Complex.I) 1 q n) / 2 =
      projectedLeftFirstTerm q n := by
  have hplus := one_add_unit_mul_pow_ne_zero Complex.I q
    (by simp) (by
      intro hzero
      have hreal := congrArg Complex.re hzero
      norm_num at hreal) hq n
  have hminus := one_add_unit_mul_pow_ne_zero (-Complex.I) q
    (by simp) (by
      intro hzero
      have hreal := congrArg Complex.re hzero
      norm_num at hreal) hq n
  have htwo := one_add_unit_mul_pow_ne_zero 1 q
    (by norm_num) (by norm_num) hq (2 * n)
  have hminus' : 1 - Complex.I * q ^ n ≠ 0 := by
    convert hminus using 1 <;> (try rfl) <;> ring
  have hdenEq :
      1 + q ^ (2 * n) =
        (1 + Complex.I * q ^ n) * (1 - Complex.I * q ^ n) := by
    rw [show q ^ (2 * n) = (q ^ n) ^ 2 by
      rw [show 2 * n = n * 2 by omega, pow_mul]]
    calc
      1 + (q ^ n) ^ 2 =
          1 - Complex.I ^ 2 * (q ^ n) ^ 2 := by
            rw [show Complex.I ^ 2 = (-1 : ℂ) by simp]
            ring
      _ = (1 + Complex.I * q ^ n) *
          (1 - Complex.I * q ^ n) := by ring
  unfold Entry_3_4_7.firstLambertTerm projectedLeftFirstTerm
  simp only [one_pow, one_mul]
  rw [show 1 + -Complex.I * q ^ n = 1 - Complex.I * q ^ n by ring]
  rw [hdenEq]
  field_simp [hplus, hminus']
  ring

theorem leftAverage_secondTerm
    (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    (Entry_3_4_7.secondLambertTerm Complex.I 1 q m +
      Entry_3_4_7.secondLambertTerm (-Complex.I) 1 q m) / 2 =
      projectedLeftSecondTerm q m := by
  have hplus := (denominatorAdmissible_I_one q hq).2.2.2.1 m
  have hminus := (denominatorAdmissible_negI_one q hq).2.2.2.1 m
  have htwo := one_add_unit_mul_pow_ne_zero 1 q
    (by norm_num) (by norm_num) hq (2 * (m + 1))
  let x : ℂ := q ^ (m + 1)
  have hdenPlus : 1 + q ^ (m + 1) / Complex.I = 1 - Complex.I * x := by
    dsimp [x]
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have hdenMinus : 1 + q ^ (m + 1) / (-Complex.I) =
      1 + Complex.I * x := by
    dsimp [x]
    rw [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  have htarget : 1 + q ^ (2 * (m + 1)) =
      (1 - Complex.I * x) * (1 + Complex.I * x) := by
    dsimp [x]
    rw [show q ^ (2 * (m + 1)) = (q ^ (m + 1)) ^ 2 by
      rw [show 2 * (m + 1) = (m + 1) * 2 by omega, pow_mul]]
    calc
      1 + (q ^ (m + 1)) ^ 2 =
          1 - Complex.I ^ 2 * (q ^ (m + 1)) ^ 2 := by
            rw [show Complex.I ^ 2 = (-1 : ℂ) by simp]
            ring
      _ = (1 - Complex.I * q ^ (m + 1)) *
          (1 + Complex.I * q ^ (m + 1)) := by ring
  have hp : 1 - Complex.I * x ≠ 0 := by
    rw [← hdenPlus]
    exact hplus
  have hm : 1 + Complex.I * x ≠ 0 := by
    rw [← hdenMinus]
    exact hminus
  unfold Entry_3_4_7.secondLambertTerm projectedLeftSecondTerm
  rw [Complex.inv_I, inv_neg, Complex.inv_I, hdenPlus, hdenMinus, htarget]
  field_simp [hp, hm]
  dsimp [x]
  simp only [one_pow, mul_one]
  calc
    Complex.I * q ^ RNotesQseries.triangular (m + 1) *
          (-(1 + Complex.I * q ^ (m + 1)) +
            (1 - Complex.I * q ^ (m + 1))) =
        -2 * Complex.I ^ 2 *
          (q ^ RNotesQseries.triangular (m + 1) * q ^ (m + 1)) := by
            ring
    _ = 2 * q ^ (RNotesQseries.triangular (m + 1) + (m + 1)) := by
      rw [show Complex.I ^ 2 = (-1 : ℂ) by simp, pow_add]
      ring

theorem leftAverage_eq_projected
    (q : ℂ) (hq : chapterDomain q) :
    (lambertSeries Complex.I 1 q + lambertSeries (-Complex.I) 1 q) / 2 =
      projectedLeftSeries q := by
  have hI : Entry_3_4_7.printedDomain Complex.I 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain (-Complex.I) 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hfI := Entry_3_4_7.firstLambertTerm_summable hI
  have hfmI := Entry_3_4_7.firstLambertTerm_summable hmI
  have hsI := Entry_3_4_7.secondLambertTerm_summable hI
  have hsmI := Entry_3_4_7.secondLambertTerm_summable hmI
  unfold lambertSeries projectedLeftSeries
    Entry_3_4_7.firstLambertSeries Entry_3_4_7.secondLambertSeries
  have hfirst :
      (∑' n : ℕ,
        (Entry_3_4_7.firstLambertTerm Complex.I 1 q n +
          Entry_3_4_7.firstLambertTerm (-Complex.I) 1 q n) / 2) =
        ∑' n : ℕ, projectedLeftFirstTerm q n := by
    apply tsum_congr
    intro n
    exact leftAverage_firstTerm q hq n
  have hsecond :
      (∑' m : ℕ,
        (Entry_3_4_7.secondLambertTerm Complex.I 1 q m +
          Entry_3_4_7.secondLambertTerm (-Complex.I) 1 q m) / 2) =
        ∑' m : ℕ, projectedLeftSecondTerm q m := by
    apply tsum_congr
    intro m
    exact leftAverage_secondTerm q hq m
  calc
    ((∑' n : ℕ, Entry_3_4_7.firstLambertTerm Complex.I 1 q n) +
          (∑' m : ℕ, Entry_3_4_7.secondLambertTerm Complex.I 1 q m) +
        ((∑' n : ℕ, Entry_3_4_7.firstLambertTerm (-Complex.I) 1 q n) +
          ∑' m : ℕ, Entry_3_4_7.secondLambertTerm (-Complex.I) 1 q m)) / 2 =
      ((∑' n : ℕ, Entry_3_4_7.firstLambertTerm Complex.I 1 q n) +
          ∑' n : ℕ, Entry_3_4_7.firstLambertTerm (-Complex.I) 1 q n) / 2 +
        ((∑' m : ℕ, Entry_3_4_7.secondLambertTerm Complex.I 1 q m) +
          ∑' m : ℕ, Entry_3_4_7.secondLambertTerm (-Complex.I) 1 q m) / 2 := by
            ring
    _ = (∑' n : ℕ,
          (Entry_3_4_7.firstLambertTerm Complex.I 1 q n +
            Entry_3_4_7.firstLambertTerm (-Complex.I) 1 q n) / 2) +
        ∑' m : ℕ,
          (Entry_3_4_7.secondLambertTerm Complex.I 1 q m +
            Entry_3_4_7.secondLambertTerm (-Complex.I) 1 q m) / 2 := by
      rw [← hfI.tsum_add hfmI, ← hsI.tsum_add hsmI,
        tsum_div_const, tsum_div_const]
    _ = (∑' n : ℕ, projectedLeftFirstTerm q n) +
        ∑' m : ℕ, projectedLeftSecondTerm q m := by rw [hfirst, hsecond]

noncomputable def balancedFirstTerm (q : ℂ) (n : ℕ) : ℂ :=
  ((1 - Complex.I) * Entry_3_4_7.firstLambertTerm 1 Complex.I q n +
    (1 + Complex.I) *
      Entry_3_4_7.firstLambertTerm 1 (-Complex.I) q n) / 2

noncomputable def balancedSecondTerm (q : ℂ) (m : ℕ) : ℂ :=
  ((1 - Complex.I) * Entry_3_4_7.secondLambertTerm 1 Complex.I q m +
    (1 + Complex.I) *
      Entry_3_4_7.secondLambertTerm 1 (-Complex.I) q m) / 2

noncomputable def projectedRightPositiveTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * q ^ (k * (2 * k + 1)) / (1 + q ^ (2 * k))

noncomputable def projectedRightOddTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * q ^ ((2 * k + 1) * (k + 1)) /
    (1 + q ^ (2 * k + 1))

noncomputable def projectedRightNegativeTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) *
    q ^ ((k + 1) * (2 * (k + 1) + 1)) /
      (1 + q ^ (2 * (k + 1)))

noncomputable def projectedRightSeries (q : ℂ) : ℂ :=
  (∑' k : ℕ, projectedRightPositiveTerm q k) +
    ∑' k : ℕ, projectedRightNegativeTerm q k

private theorem triangular_even (k : ℕ) :
    RNotesQseries.triangular (2 * k) = k * (2 * k + 1) := by
  have h := RNotesQseries.two_mul_triangular (2 * k)
  nlinarith

private theorem triangular_odd (k : ℕ) :
    RNotesQseries.triangular (2 * k + 1) =
      (2 * k + 1) * (k + 1) := by
  have h := RNotesQseries.two_mul_triangular (2 * k + 1)
  nlinarith

private theorem triangular_even_succ (k : ℕ) :
    RNotesQseries.triangular (2 * k + 2) =
      (k + 1) * (2 * (k + 1) + 1) := by
  have h := RNotesQseries.two_mul_triangular (2 * k + 2)
  nlinarith

private theorem I_pow_even (k : ℕ) :
    Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, show Complex.I ^ 2 = (-1 : ℂ) by simp]

private theorem negI_pow_even (k : ℕ) :
    (-Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k := by
  rw [pow_mul, show (-Complex.I) ^ 2 = (-1 : ℂ) by
    simp [pow_two]]

private theorem I_pow_odd (k : ℕ) :
    Complex.I ^ (2 * k + 1) = Complex.I * (-1 : ℂ) ^ k := by
  rw [pow_add, I_pow_even]
  ring

private theorem negI_pow_odd (k : ℕ) :
    (-Complex.I) ^ (2 * k + 1) = -Complex.I * (-1 : ℂ) ^ k := by
  rw [pow_add, negI_pow_even]
  ring

theorem balancedFirstTerm_even (q : ℂ) (k : ℕ) :
    balancedFirstTerm q (2 * k) = projectedRightPositiveTerm q k := by
  unfold balancedFirstTerm projectedRightPositiveTerm
    Entry_3_4_7.firstLambertTerm
  simp only [one_mul]
  rw [I_pow_even, negI_pow_even, triangular_even]
  ring

theorem balancedFirstTerm_odd (q : ℂ) (k : ℕ) :
    balancedFirstTerm q (2 * k + 1) = projectedRightOddTerm q k := by
  unfold balancedFirstTerm projectedRightOddTerm
    Entry_3_4_7.firstLambertTerm
  simp only [one_mul]
  rw [I_pow_odd, negI_pow_odd, triangular_odd]
  ring_nf
  simp

theorem balancedSecondTerm_even (q : ℂ) (k : ℕ) :
    balancedSecondTerm q (2 * k) = -projectedRightOddTerm q k := by
  unfold balancedSecondTerm projectedRightOddTerm
    Entry_3_4_7.secondLambertTerm
  simp only [inv_one, one_mul, div_one]
  rw [Complex.inv_I, inv_neg, Complex.inv_I]
  simp only [neg_neg]
  rw [negI_pow_odd, I_pow_odd, triangular_odd]
  ring_nf
  simp

theorem balancedSecondTerm_odd (q : ℂ) (k : ℕ) :
    balancedSecondTerm q (2 * k + 1) = projectedRightNegativeTerm q k := by
  unfold balancedSecondTerm projectedRightNegativeTerm
    Entry_3_4_7.secondLambertTerm
  simp only [inv_one, one_mul, div_one]
  rw [Complex.inv_I, inv_neg, Complex.inv_I]
  simp only [neg_neg]
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    negI_pow_even, I_pow_even,
    show 2 * (k + 1) = 2 * k + 2 by omega,
    triangular_even_succ]
  ring_nf

theorem balancedFirstTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (balancedFirstTerm q) := by
  have hI : Entry_3_4_7.printedDomain 1 Complex.I q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain 1 (-Complex.I) q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hs :=
    ((Entry_3_4_7.firstLambertTerm_summable hI).mul_left (1 - Complex.I)).add
      ((Entry_3_4_7.firstLambertTerm_summable hmI).mul_left (1 + Complex.I))
  apply (hs.mul_right (2 : ℂ)⁻¹).congr
  intro n
  simp only [balancedFirstTerm, div_eq_mul_inv]

theorem balancedSecondTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (balancedSecondTerm q) := by
  have hI : Entry_3_4_7.printedDomain 1 Complex.I q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain 1 (-Complex.I) q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hs :=
    ((Entry_3_4_7.secondLambertTerm_summable hI).mul_left (1 - Complex.I)).add
      ((Entry_3_4_7.secondLambertTerm_summable hmI).mul_left (1 + Complex.I))
  apply (hs.mul_right (2 : ℂ)⁻¹).congr
  intro m
  simp only [balancedSecondTerm, div_eq_mul_inv]

theorem rightPolarization_eq_balanced
    (q : ℂ) (hq : chapterDomain q) :
    ((1 - Complex.I) * lambertSeries 1 Complex.I q +
      (1 + Complex.I) * lambertSeries 1 (-Complex.I) q) / 2 =
      (∑' n : ℕ, balancedFirstTerm q n) +
        ∑' m : ℕ, balancedSecondTerm q m := by
  have hI : Entry_3_4_7.printedDomain 1 Complex.I q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain 1 (-Complex.I) q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hfI := Entry_3_4_7.firstLambertTerm_summable hI
  have hfmI := Entry_3_4_7.firstLambertTerm_summable hmI
  have hsI := Entry_3_4_7.secondLambertTerm_summable hI
  have hsmI := Entry_3_4_7.secondLambertTerm_summable hmI
  have hfirst :
      (∑' n : ℕ, balancedFirstTerm q n) =
        ((1 - Complex.I) *
            ∑' n : ℕ, Entry_3_4_7.firstLambertTerm 1 Complex.I q n) / 2 +
          ((1 + Complex.I) *
            ∑' n : ℕ,
              Entry_3_4_7.firstLambertTerm 1 (-Complex.I) q n) / 2 := by
    unfold balancedFirstTerm
    rw [tsum_div_const,
      ((hfI.mul_left (1 - Complex.I)).tsum_add
        (hfmI.mul_left (1 + Complex.I))),
      tsum_mul_left, tsum_mul_left]
    ring
  have hsecond :
      (∑' m : ℕ, balancedSecondTerm q m) =
        ((1 - Complex.I) *
            ∑' m : ℕ, Entry_3_4_7.secondLambertTerm 1 Complex.I q m) / 2 +
          ((1 + Complex.I) *
            ∑' m : ℕ,
              Entry_3_4_7.secondLambertTerm 1 (-Complex.I) q m) / 2 := by
    unfold balancedSecondTerm
    rw [tsum_div_const,
      ((hsI.mul_left (1 - Complex.I)).tsum_add
        (hsmI.mul_left (1 + Complex.I))),
      tsum_mul_left, tsum_mul_left]
    ring
  unfold lambertSeries Entry_3_4_7.firstLambertSeries
    Entry_3_4_7.secondLambertSeries
  rw [hfirst, hsecond]
  ring

theorem balancedSeries_eq_projected
    (q : ℂ) (hq : chapterDomain q) :
    (∑' n : ℕ, balancedFirstTerm q n) +
        (∑' m : ℕ, balancedSecondTerm q m) =
      projectedRightSeries q := by
  have hfirst := balancedFirstTerm_summable q hq
  have hsecond := balancedSecondTerm_summable q hq
  have hfirstEven : Summable (fun k : ℕ => balancedFirstTerm q (2 * k)) :=
    hfirst.comp_injective (fun _ _ h => by omega)
  have hfirstOdd : Summable (fun k : ℕ => balancedFirstTerm q (2 * k + 1)) :=
    hfirst.comp_injective (fun _ _ h => by omega)
  have hsecondEven : Summable (fun k : ℕ => balancedSecondTerm q (2 * k)) :=
    hsecond.comp_injective (fun _ _ h => by omega)
  have hsecondOdd : Summable (fun k : ℕ => balancedSecondTerm q (2 * k + 1)) :=
    hsecond.comp_injective (fun _ _ h => by omega)
  have hsplitFirst := tsum_even_add_odd
    (f := balancedFirstTerm q) hfirstEven hfirstOdd
  have hsplitSecond := tsum_even_add_odd
    (f := balancedSecondTerm q) hsecondEven hsecondOdd
  have hevenFirst :
      (∑' k : ℕ, balancedFirstTerm q (2 * k)) =
        ∑' k : ℕ, projectedRightPositiveTerm q k := by
    apply tsum_congr
    intro k
    exact balancedFirstTerm_even q k
  have hoddFirst :
      (∑' k : ℕ, balancedFirstTerm q (2 * k + 1)) =
        ∑' k : ℕ, projectedRightOddTerm q k := by
    apply tsum_congr
    intro k
    exact balancedFirstTerm_odd q k
  have hevenSecond :
      (∑' k : ℕ, balancedSecondTerm q (2 * k)) =
        ∑' k : ℕ, -projectedRightOddTerm q k := by
    apply tsum_congr
    intro k
    exact balancedSecondTerm_even q k
  have hoddSecond :
      (∑' k : ℕ, balancedSecondTerm q (2 * k + 1)) =
        ∑' k : ℕ, projectedRightNegativeTerm q k := by
    apply tsum_congr
    intro k
    exact balancedSecondTerm_odd q k
  unfold projectedRightSeries
  rw [← hsplitFirst, ← hsplitSecond, hevenFirst, hoddFirst,
    hevenSecond, hoddSecond, tsum_neg]
  ring

theorem baileyFactor_eq_oddProductRatio
    (q : ℂ) (hq : chapterDomain q) :
    baileyFactor q =
      qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) := by
  have hq2 := norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_even_odd (-q) q hq
  have hsplit' :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hsplit using 1 <;> (try rfl) <;> ring
  have hrec := Chapter01.Entry_1_5_3.reciprocalProduct q hq
  have hB : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hC : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  rw [hsplit'] at hrec
  have hquot :
      qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        1 / qPochhammerInfinity q (q ^ 2) :=
    (eq_div_iff hB).2 hrec
  rw [baileyFactor, hsplit']
  calc
    (qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2)) ^ 2 /
        qPochhammerInfinity (-q ^ 2) (q ^ 2) =
      qPochhammerInfinity (-q) (q ^ 2) *
        (qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
            field_simp [hC]
    _ = qPochhammerInfinity (-q) (q ^ 2) *
        (1 / qPochhammerInfinity q (q ^ 2)) := by rw [hquot]
    _ = qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) := by ring

theorem equation_3_6_15
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    projectedLeftSeries q =
      qPochhammerInfinity (-q) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2) *
        projectedRightSeries q := by
  rw [← leftAverage_eq_projected q hq, baileyPolarized q hq hq0,
    rightPolarization_eq_balanced q hq, balancedSeries_eq_projected q hq,
    baileyFactor_eq_oddProductRatio q hq]

/-! ## The reciprocal-theta dissection in equation (3.6.10) -/

noncomputable def sourcePairTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-q) ^ RNotesQseries.triangular k * (1 + (-q) ^ k) /
    (1 + q ^ (2 * k))

theorem projectedLeft_pair_eq_sourcePair (q : ℂ) (m : ℕ) :
    projectedLeftFirstTerm (-q) (m + 1) +
        projectedLeftSecondTerm (-q) m =
      sourcePairTerm q (m + 1) := by
  unfold projectedLeftFirstTerm projectedLeftSecondTerm sourcePairTerm
  rw [show (-q) ^ (2 * (m + 1)) = q ^ (2 * (m + 1)) by
    rw [neg_pow]
    simp]
  rw [pow_add]
  ring

theorem projectedLeftFirstTerm_neg_zero (q : ℂ) :
    projectedLeftFirstTerm (-q) 0 = 1 / 2 := by
  norm_num [projectedLeftFirstTerm, RNotesQseries.triangular]

theorem projectedLeftFirstTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (projectedLeftFirstTerm q) := by
  have hI : Entry_3_4_7.printedDomain Complex.I 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain (-Complex.I) 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hs := ((Entry_3_4_7.firstLambertTerm_summable hI).add
    (Entry_3_4_7.firstLambertTerm_summable hmI)).mul_right (2 : ℂ)⁻¹
  apply hs.congr
  intro n
  simpa [div_eq_mul_inv] using leftAverage_firstTerm q hq n

theorem projectedLeftSecondTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (projectedLeftSecondTerm q) := by
  have hI : Entry_3_4_7.printedDomain Complex.I 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hmI : Entry_3_4_7.printedDomain (-Complex.I) 1 q :=
    ⟨hq, by norm_num, by norm_num⟩
  have hs := ((Entry_3_4_7.secondLambertTerm_summable hI).add
    (Entry_3_4_7.secondLambertTerm_summable hmI)).mul_right (2 : ℂ)⁻¹
  apply hs.congr
  intro m
  simpa [div_eq_mul_inv] using leftAverage_secondTerm q hq m

theorem sourcePairTail_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (fun m : ℕ => sourcePairTerm q (m + 1)) := by
  have hqneg : chapterDomain (-q) := by
    simpa [chapterDomain] using hq
  have hfirst : Summable
      (fun m : ℕ => projectedLeftFirstTerm (-q) (m + 1)) :=
    (summable_nat_add_iff 1).2
      (projectedLeftFirstTerm_summable (-q) hqneg)
  have hsecond := projectedLeftSecondTerm_summable (-q) hqneg
  apply (hfirst.add hsecond).congr
  intro m
  exact projectedLeft_pair_eq_sourcePair q m

theorem projectedLeft_neg_eq_sourcePairs
    (q : ℂ) (hq : chapterDomain q) :
    projectedLeftSeries (-q) =
      1 / 2 + ∑' m : ℕ, sourcePairTerm q (m + 1) := by
  have hqneg : chapterDomain (-q) := by
    simpa [chapterDomain] using hq
  have hfirst := projectedLeftFirstTerm_summable (-q) hqneg
  have hfirstTail : Summable
      (fun m : ℕ => projectedLeftFirstTerm (-q) (m + 1)) :=
    (summable_nat_add_iff 1).2 hfirst
  have hsecond := projectedLeftSecondTerm_summable (-q) hqneg
  unfold projectedLeftSeries
  rw [hfirst.tsum_eq_zero_add, projectedLeftFirstTerm_neg_zero]
  rw [add_assoc, ← hfirstTail.tsum_add hsecond]
  apply congrArg (fun z : ℂ => 1 / 2 + z)
  exact tsum_congr (projectedLeft_pair_eq_sourcePair q)

theorem sourcePair_add_negIPair_odd (q : ℂ) (k : ℕ) :
    sourcePairTerm q (2 * k + 1) +
        PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (2 * k + 1) = 0 := by
  unfold sourcePairTerm PartI.Chapter12.Entry_12_2_2.negIPairTerm
  rw [show (-q) ^ (2 * (2 * k + 1)) = q ^ (2 * (2 * k + 1)) by
    calc
      _ = ((-q) ^ 2) ^ (2 * k + 1) := pow_mul (-q) 2 (2 * k + 1)
      _ = (q ^ 2) ^ (2 * k + 1) := by rw [show (-q) ^ 2 = q ^ 2 by ring]
      _ = _ := (pow_mul q 2 (2 * k + 1)).symm]
  rw [Odd.neg_one_pow ⟨k, rfl⟩]
  ring

theorem sourcePair_add_negIPair_even (q : ℂ) (k : ℕ) :
    sourcePairTerm q (2 * (k + 1)) +
        PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (2 * (k + 1)) =
      2 * WatsonI.pairedPositiveTerm (-q) (k + 1) := by
  unfold sourcePairTerm PartI.Chapter12.Entry_12_2_2.negIPairTerm
    WatsonI.pairedPositiveTerm WatsonI.pairFactor
  rw [show (-q) ^ (2 * (2 * (k + 1))) = q ^ (2 * (2 * (k + 1))) by
    calc
      _ = ((-q) ^ 2) ^ (2 * (k + 1)) := pow_mul (-q) 2 (2 * (k + 1))
      _ = (q ^ 2) ^ (2 * (k + 1)) := by rw [show (-q) ^ 2 = q ^ 2 by ring]
      _ = _ := (pow_mul q 2 (2 * (k + 1))).symm]
  rw [Even.neg_one_pow (even_two_mul (k + 1))]
  rw [triangular_even]
  rw [show (-q) ^ 2 = q ^ 2 by ring]
  rw [show q ^ (2 * (2 * (k + 1))) = (q ^ 2) ^ (2 * (k + 1)) by
    exact pow_mul q 2 (2 * (k + 1))]
  have hsign : (-1 : ℂ) ^ (k * 7) = (-1 : ℂ) ^ (k * 5) := by
    rw [show k * 7 = k * 5 + 2 * k by ring, pow_add, pow_mul]
    norm_num
  ring_nf
  rw [hsign]

theorem source_partial_fraction_dissection
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (1 + Complex.I) * WatsonI.iBilateralSeries (-q) =
      projectedLeftSeries (-q) +
        (1 / 2 + ∑' m : ℕ,
          PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (m + 1)) := by
  have hsource := sourcePairTail_summable q hq
  have hneg : Summable (fun m : ℕ =>
      PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (m + 1)) :=
    (summable_nat_add_iff 1).2
      (PartI.Chapter12.Entry_12_2_2.negIPairTerm_summable
        (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ))
  let g : ℕ → ℂ := fun m =>
    sourcePairTerm q (m + 1) +
      PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (m + 1)
  have hg : Summable g := hsource.add hneg
  have hgeven : Summable (fun k : ℕ => g (2 * k)) :=
    hg.comp_injective (fun _ _ h => by omega)
  have hgodd : Summable (fun k : ℕ => g (2 * k + 1)) :=
    hg.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd (f := g) hgeven hgodd
  have heven : (∑' k : ℕ, g (2 * k)) = 0 := by
    calc
      _ = ∑' _k : ℕ, (0 : ℂ) := by
        apply tsum_congr
        intro k
        exact sourcePair_add_negIPair_odd q k
      _ = 0 := tsum_zero
  have hodd :
      (∑' k : ℕ, g (2 * k + 1)) =
        2 * ∑' k : ℕ, WatsonI.pairedPositiveTerm (-q) (k + 1) := by
    calc
      _ = ∑' k : ℕ, 2 * WatsonI.pairedPositiveTerm (-q) (k + 1) := by
        apply tsum_congr
        intro k
        exact sourcePair_add_negIPair_even q k
      _ = _ := tsum_mul_left
  have hgsum :
      (∑' m : ℕ, g m) =
        2 * ∑' k : ℕ, WatsonI.pairedPositiveTerm (-q) (k + 1) := by
    rw [← hsplit, heven, hodd, zero_add]
  have hi := WatsonI.iBilateralSeries_eq_pairedPositive
    (-q) (neg_ne_zero.mpr hq0) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  rw [hi, projectedLeft_neg_eq_sourcePairs q hq]
  calc
    1 + 2 * (∑' k : ℕ, WatsonI.pairedPositiveTerm (-q) (k + 1)) =
        1 + ∑' m : ℕ, g m := by rw [hgsum]
    _ = (1 / 2 + ∑' m : ℕ, sourcePairTerm q (m + 1)) +
        (1 / 2 + ∑' m : ℕ,
          PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (m + 1)) := by
      rw [hsource.tsum_add hneg]
      ring

theorem neg_i_correction_product
    (q : ℂ) (hq : chapterDomain q) :
    1 / 2 + ∑' m : ℕ,
        PartI.Chapter12.Entry_12_2_2.negIPairTerm (-q) (m + 1) =
      qPochhammerInfinity (-q) (q ^ 2) ^ 2 *
        qPochhammerInfinity (q ^ 2) (q ^ 2) ^ 2 /
          (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
  have h := PartI.Chapter12.Entry_12_2_2.neg_i_paired_sum_product
    (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  have hsplit := qPochhammerInfinity_even_odd (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
  have hsplit' :
      qPochhammerInfinity (-q) (-q) =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    convert hsplit using 1 <;> (try rfl) <;> ring
  rw [hsplit'] at h
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

theorem equation_3_6_10
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    leftSeries q =
      qPochhammerInfinity (-q) (q ^ 2) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
        projectedLeftSeries (-q) +
      qPochhammerInfinity (-q) (q ^ 2) * Entry_3_6_4.phi q /
        (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
  have hsource := sourceWatsonIdentity q hq hq0
  have hsplit := source_partial_fraction_dissection q hq hq0
  have hcorrection := neg_i_correction_product q hq
  have hphi := ramanujanTheta_eq_thetaProduct q q hq0 hq0 (by
    simpa [pow_two] using norm_sq_lt_one q hq)
  have hphi' :
      Entry_3_6_4.phi q =
        qPochhammerInfinity (-q) (q ^ 2) ^ 2 *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [Entry_3_6_4.phi, ramanujanThetaProduct, pow_two] using hphi
  have hE : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq)
  rw [hsplit, hcorrection] at hsource
  rw [← hsource, hphi']
  field_simp [hE]

theorem projectedRight_neg_eq_watsonBilateral
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    projectedRightSeries (-q) = watsonBilateralSeries q := by
  have hpositive := Watson.lambertPositiveTerm_summable q hq
  have htail : Summable (fun k : ℕ => Watson.lambertPositiveTerm q (k + 1)) :=
    (summable_nat_add_iff 1).2 hpositive
  unfold projectedRightSeries
  rw [watsonBilateralSeries_eq_positive q hq hq0]
  have hpos :
      (∑' k : ℕ, projectedRightPositiveTerm (-q) k) =
        ∑' k : ℕ, Watson.lambertPositiveTerm q k := by
    apply tsum_congr
    intro k
    unfold projectedRightPositiveTerm Watson.lambertPositiveTerm
    have hparity : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k * (2 * k + 1)) = 1 := by
      rw [← pow_add]
      have heven : k + k * (2 * k + 1) = 2 * (k * (k + 1)) := by ring
      rw [heven, pow_mul]
      norm_num
    rw [show (-q) ^ (k * (2 * k + 1)) =
        (-1 : ℂ) ^ (k * (2 * k + 1)) * q ^ (k * (2 * k + 1)) by
      exact neg_pow q (k * (2 * k + 1))]
    rw [show (-q) ^ (2 * k) = (q ^ 2) ^ k by
      rw [pow_mul, show (-q) ^ 2 = q ^ 2 by ring]]
    rw [← mul_assoc, hparity, one_mul]
    congr 2
    ring
  have hneg :
      (∑' k : ℕ, projectedRightNegativeTerm (-q) k) =
        ∑' k : ℕ, Watson.lambertPositiveTerm q (k + 1) := by
    apply tsum_congr
    intro k
    unfold projectedRightNegativeTerm Watson.lambertPositiveTerm
    have hparity :
        (-1 : ℂ) ^ (k + 1) *
          (-1 : ℂ) ^ ((k + 1) * (2 * (k + 1) + 1)) = 1 := by
      rw [← pow_add]
      have heven :
          (k + 1) + (k + 1) * (2 * (k + 1) + 1) =
            2 * ((k + 1) * (k + 2)) := by ring
      rw [heven, pow_mul]
      norm_num
    rw [show (-q) ^ ((k + 1) * (2 * (k + 1) + 1)) =
        (-1 : ℂ) ^ ((k + 1) * (2 * (k + 1) + 1)) *
          q ^ ((k + 1) * (2 * (k + 1) + 1)) by
      exact neg_pow q ((k + 1) * (2 * (k + 1) + 1))]
    rw [show (-q) ^ (2 * (k + 1)) = (q ^ 2) ^ (k + 1) by
      rw [pow_mul, show (-q) ^ 2 = q ^ 2 by ring]]
    rw [← mul_assoc, hparity, one_mul]
    congr 2
    ring
  rw [hpos, hneg, hpositive.tsum_eq_zero_add]
  norm_num [Watson.lambertPositiveTerm]
  ring

theorem source_identity_punctured
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    statement q := by
  have hqneg : chapterDomain (-q) := by
    simpa [chapterDomain] using hq
  have h10 := equation_3_6_10 q hq hq0
  have h15 := equation_3_6_15 (-q) hqneg (neg_ne_zero.mpr hq0)
  simp only [neg_neg] at h15
  rw [show (-q) ^ 2 = q ^ 2 by ring] at h15
  have h13 := equation_3_6_13 q hq hq0
  have hproduct := productTerm_eq_phi_sq_div_psi q hq
  rw [projectedRight_neg_eq_watsonBilateral q hq hq0] at h15
  have hA : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) (norm_sq_lt_one q hq)
  have hE : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq)
  have hfirst :
      qPochhammerInfinity (-q) (q ^ 2) /
            qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) /
              qPochhammerInfinity (-q) (q ^ 2) * watsonBilateralSeries q) =
        qPochhammerInfinity q (q ^ 2) /
            qPochhammerInfinity (q ^ 2) (q ^ 2) * watsonBilateralSeries q := by
    field_simp [hA, hE]
  have hcorrection :
      qPochhammerInfinity (-q) (q ^ 2) * Entry_3_6_4.phi q /
          (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) =
        (2 : ℂ)⁻¹ *
          (Entry_3_6_4.phi q ^ 2 / PartII.Chapter01.Entry_1_6_6.psi q) := by
    calc
      _ = (2 : ℂ)⁻¹ *
          (qPochhammerInfinity (-q) (q ^ 2) * Entry_3_6_4.phi q /
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
      _ = _ := by rw [hproduct]
  rw [statement, sourceRhs, h10, h15, hfirst, h13, hcorrection]

theorem source_identity (q : ℂ) (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · exact source_identity_punctured q hq hq0

end RNotes.PartII.Chapter03.Entry_3_6_6


