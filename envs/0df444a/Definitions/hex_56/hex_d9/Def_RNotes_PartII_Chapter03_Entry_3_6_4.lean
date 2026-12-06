-- Prove2me | Definitions.hex_56.hex_d9.Def_RNotes_PartII_Chapter03_Entry_3_6_4
-- name    : RNotes_PartII_Chapter03_Entry_3_6_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:22:39.290923+00:00
-- url     : https://prove2.me/theorems/56d9fbfb-2933-5c54-90de-906d37121ab8
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_4
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 96 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_4 of the rnote repository at 10f18208.

import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_33.hex_b7.Def_RNotes_PartII_Chapter02_Entry_2_3_2
import Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1
import Definitions.hex_2c.hex_48.Def_RNotes_PartII_Chapter03_Entry_3_5_1
import Definitions.hex_4f.hex_56.Def_RNotes_PartII_Chapter03_Entry_3_6_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.6.4

Andrews--Berndt, Part II, Entry 3.6.4, printed pages 77--78, records

```text
  phi(q) * (2 * sum n in Z, q^(n^2+n)/(1+q^(2*n)))
    - 8 * psi(q^2) * sum n>=1, q^(n^2)/(1+q^(2*n-1))
  = phi(-q)^3.
```

The bilateral quotient has removable negative powers at `q=0`.  Its
continued form below uses the source symmetry between the indices `n` and
`-n`: the zeroth term is `1/2`, and every positive term occurs twice.  Away
from `q=0` this is exactly the printed bilateral series.

The source proves the identity through the reciprocal-theta partial fraction
formula in Part I, Entry 12.2.2.  We keep that dependency visible rather than
silently replacing it by numerical evidence or a totalized divergent sum.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_4

open RNotes
open Filter
open scoped Topology

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def puncturedDomain (q : ℂ) : Prop :=
  chapterDomain q ∧ q ≠ 0

/-! ## Source functions and Lambert series -/

/-- Ramanujan's `phi(q)=sum_{n in Z} q^(n^2)`. -/
noncomputable def phi (q : ℂ) : ℂ :=
  ramanujanTheta q q

/-- Ramanujan's unilateral triangular series `psi(q)`. -/
noncomputable def psi (q : ℂ) : ℂ :=
  PartII.Chapter01.Entry_1_6_6.psi q

/-- The printed bilateral Lambert summand, meaningful in ordinary source
semantics when `q` is nonzero. -/
noncomputable def literalFirstTerm (q : ℂ) (n : ℤ) : ℂ :=
  q ^ (n ^ 2 + n) / (1 + q ^ (2 * n))

noncomputable def literalFirstSeries (q : ℂ) : ℂ :=
  ∑' n : ℤ, literalFirstTerm q n

/-- The common value of the printed summands at the indices `n` and `-n`,
for a nonnegative index. -/
noncomputable def firstPositiveTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2 + n) / (1 + q ^ (2 * n))

/-- The negative-power-free continuation of the first bilateral series. -/
noncomputable def firstSeries (q : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ + 2 * ∑' k : ℕ, firstPositiveTerm q (k + 1)

/-- The second printed sum, with its index shifted from `n>=1`. -/
noncomputable def secondTerm (q : ℂ) (k : ℕ) : ℂ :=
  q ^ ((k + 1) ^ 2) / (1 + q ^ (2 * k + 1))

noncomputable def secondSeries (q : ℂ) : ℂ :=
  ∑' k : ℕ, secondTerm q k

noncomputable def statement (q : ℂ) : Prop :=
  phi q * (2 * firstSeries q) -
      8 * psi (q ^ 2) * secondSeries q =
    phi (-q) ^ 3

/-- The equation exactly as printed, retaining the bilateral `ℤ`-sum. -/
noncomputable def literalStatement (q : ℂ) : Prop :=
  phi q * (2 * literalFirstSeries q) -
      8 * psi (q ^ 2) * secondSeries q =
    phi (-q) ^ 3

/-! ## Denominators and absolute convergence -/

theorem norm_q_pow_lt_one (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem one_add_pow_ne_zero (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : 1 + q ^ k ≠ 0 := by
  intro hzero
  have heq : q ^ k = -1 := eq_neg_of_add_eq_zero_right hzero
  have hnorm := norm_q_pow_lt_one q hq k hk
  rw [heq, norm_neg, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem one_add_zpow_ne_zero (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (k : ℤ) :
    1 + q ^ k ≠ 0 := by
  cases k with
  | ofNat n =>
      change 1 + q ^ (n : ℤ) ≠ 0
      rw [zpow_natCast]
      by_cases hn : n = 0
      · subst n
        norm_num
      · exact one_add_pow_ne_zero q hq n hn
  | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
      intro hzero
      have hpow0 : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
      have hinv : (q ^ (n + 1))⁻¹ = -1 :=
        eq_neg_of_add_eq_zero_right hzero
      have hpow : q ^ (n + 1) = -1 := by
        have h := congrArg Inv.inv hinv
        simpa [hpow0] using h
      exact one_add_pow_ne_zero q hq (n + 1) (by omega) (by
        rw [hpow]
        ring)

/-- Every denominator in the negative-power-free source statement is
nonzero on the full chapter disk. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, 1 + q ^ (2 * n) ≠ 0) ∧
      (∀ k : ℕ, 1 + q ^ (2 * k + 1) ≠ 0) := by
  constructor
  · intro n
    by_cases hn : n = 0
    · subst n
      norm_num
    · exact one_add_pow_ne_zero q hq (2 * n) (by omega)
  · intro k
    exact one_add_pow_ne_zero q hq (2 * k + 1) (by omega)

/-- Reciprocals of a geometrically shifted `1+q^n` denominator are
uniformly bounded. -/
theorem exists_one_add_pow_inv_norm_bound
    (c q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(1 + c * q ^ n)⁻¹‖ ≤ C := by
  have hpow : Tendsto (fun n : ℕ => c * q ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul c
  have hden : Tendsto (fun n : ℕ => 1 + c * q ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hinv : Tendsto (fun n : ℕ => (1 + c * q ^ n)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa using hden.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + c * q ^ 0)⁻¹)).trans (hC _ ⟨0, rfl⟩)
  exact ⟨C, hC0, fun n => hC _ ⟨n, rfl⟩⟩

private theorem firstNumerator_eq_thetaNatTerm (q : ℂ) (n : ℕ) :
    q ^ (n ^ 2 + n) = thetaNatTerm (q ^ 2) (q ^ 2) n := by
  unfold thetaNatTerm
  rw [← pow_add, ← pow_mul]
  congr 1
  have hsquare := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

theorem firstPositiveTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (firstPositiveTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_q_pow_lt_one q hq 2 (by norm_num)
  obtain ⟨C, hC0, hC⟩ :=
    exists_one_add_pow_inv_norm_bound 1 (q ^ 2) hq2
  have hmajor : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm (q ^ 2) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (q ^ 2) (q ^ 2) hq2).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [firstPositiveTerm, div_eq_mul_inv, norm_mul,
    firstNumerator_eq_thetaNatTerm]
  have hden :
      ‖(1 + (1 : ℂ) * (q ^ 2) ^ n)⁻¹‖ ≤ C := hC n
  rw [one_mul, ← pow_mul] at hden
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left hden
      (norm_nonneg (thetaNatTerm (q ^ 2) (q ^ 2) n)))

private theorem secondNumerator_eq_thetaNatTerm (q : ℂ) (n : ℕ) :
    q ^ (n ^ 2) = thetaNatTerm q (q ^ 2) n := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_add]
  congr 1
  have hsquare := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

theorem secondTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (secondTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_q_pow_lt_one q hq 2 (by norm_num)
  obtain ⟨C, hC0, hC⟩ :=
    exists_one_add_pow_inv_norm_bound q (q ^ 2) hq2
  have hbase : Summable (fun n : ℕ =>
      C * ‖thetaNatTerm q (q ^ 2) n‖) :=
    (summable_thetaNatTerm q (q ^ 2) hq2).norm.mul_left C
  have hmajor : Summable (fun k : ℕ =>
      C * ‖thetaNatTerm q (q ^ 2) (k + 1)‖) :=
    (summable_nat_add_iff 1).2 hbase
  apply hmajor.of_norm_bounded
  intro k
  rw [secondTerm, div_eq_mul_inv, norm_mul,
    secondNumerator_eq_thetaNatTerm]
  have hden :
      ‖(1 + q * (q ^ 2) ^ k)⁻¹‖ ≤ C := hC k
  rw [← pow_mul] at hden
  have hden' : ‖(1 + q ^ (2 * k + 1))⁻¹‖ ≤ C := by
    simpa [pow_succ, mul_comm] using hden
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left hden'
      (norm_nonneg (thetaNatTerm q (q ^ 2) (k + 1))))

theorem firstSeries_summable_tail (q : ℂ) (hq : chapterDomain q) :
    Summable (fun k : ℕ => firstPositiveTerm q (k + 1)) :=
  (summable_nat_add_iff 1).2 (firstPositiveTerm_summable q hq)

/-! ## Literal bilateral relation away from the removable endpoint -/

theorem literalFirstTerm_natCast (q : ℂ) (n : ℕ) :
    literalFirstTerm q (n : ℤ) = firstPositiveTerm q n := by
  unfold literalFirstTerm firstPositiveTerm
  have hnum : (n : ℤ) ^ 2 + (n : ℤ) = ((n ^ 2 + n : ℕ) : ℤ) := by
    norm_num
  have hden : 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) := by
    norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]

theorem literalFirstTerm_neg_natCast
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    literalFirstTerm q (-(n : ℤ)) = firstPositiveTerm q n := by
  by_cases hn : n = 0
  · subst n
    norm_num [literalFirstTerm, firstPositiveTerm]
  unfold literalFirstTerm firstPositiveTerm
  rw [show (-(n : ℤ)) ^ 2 + (-(n : ℤ)) = (n : ℤ) ^ 2 - n by ring,
    show 2 * (-(n : ℤ)) = -(2 * (n : ℤ)) by ring,
    ← zpow_natCast q (n ^ 2 + n),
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

theorem literalFirstTerm_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (literalFirstTerm q) := by
  have hnonnegative := firstPositiveTerm_summable q hq
  have hnegative := firstSeries_summable_tail q hq
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (firstPositiveTerm q) (fun n => firstPositiveTerm q (n + 1))) :=
    hnonnegative.int_rec hnegative
  apply hrec.congr
  intro z
  cases z with
  | ofNat n =>
      exact (literalFirstTerm_natCast q n).symm
  | negSucc n =>
      first | exact (literalFirstTerm_neg_natCast q hq0 (n + 1)).symm
            | (have hsimpa_aux := (literalFirstTerm_neg_natCast q hq0 (n + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (literalFirstTerm_neg_natCast q hq0 (n + 1)).symm; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (literalFirstTerm_neg_natCast q hq0 (n + 1)).symm)
            | simpa only [Int.negSucc_eq] using (literalFirstTerm_neg_natCast q hq0 (n + 1)).symm

/-- On the punctured disk, the literal bilateral series equals its
negative-power-free continuation. -/
theorem literalFirstSeries_eq_firstSeries (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    literalFirstSeries q = firstSeries q := by
  have hnonnegative := firstPositiveTerm_summable q hq
  have hnegative := firstSeries_summable_tail q hq
  have hterms : literalFirstTerm q =
      Int.rec (motive := fun _ => ℂ) (firstPositiveTerm q)
        (fun n => firstPositiveTerm q (n + 1)) := by
    funext z
    cases z with
    | ofNat n =>
        exact literalFirstTerm_natCast q n
    | negSucc n =>
        first | exact literalFirstTerm_neg_natCast q hq0 (n + 1)
              | (have hsimpa_aux := literalFirstTerm_neg_natCast q hq0 (n + 1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := literalFirstTerm_neg_natCast q hq0 (n + 1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using literalFirstTerm_neg_natCast q hq0 (n + 1))
              | simpa only [Int.negSucc_eq] using literalFirstTerm_neg_natCast q hq0 (n + 1)
  have hsplit := hnonnegative.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  have hzero : firstPositiveTerm q 0 = (2 : ℂ)⁻¹ := by
    norm_num [firstPositiveTerm]
  unfold literalFirstSeries firstSeries
  rw [hterms, tsum_int_rec hnonnegative hnegative, ← hsplit, hzero]
  ring

theorem statement_iff_literalStatement (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    statement q ↔ literalStatement q := by
  rw [statement, literalStatement,
    literalFirstSeries_eq_firstSeries q hq hq0]

/-! ## The removable endpoint -/

@[simp] theorem phi_zero : phi 0 = 1 := by
  simp [phi, ramanujanTheta_right_zero]

@[simp] theorem psi_zero : psi 0 = 1 := by
  rw [psi, PartII.Chapter01.Entry_1_6_6.psi_eq_theta]
  simp [ramanujanTheta_right_zero]

@[simp] theorem firstSeries_zero : firstSeries 0 = (2 : ℂ)⁻¹ := by
  have hterm : ∀ k : ℕ, firstPositiveTerm 0 (k + 1) = 0 := by
    intro k
    unfold firstPositiveTerm
    rw [zero_pow (by omega : (k + 1) ^ 2 + (k + 1) ≠ 0)]
    simp
  unfold firstSeries
  rw [tsum_congr hterm, tsum_zero]
  ring

@[simp] theorem secondSeries_zero : secondSeries 0 = 0 := by
  have hterm : ∀ k : ℕ, secondTerm 0 k = 0 := by
    intro k
    unfold secondTerm
    rw [zero_pow (pow_ne_zero 2 (by omega : k + 1 ≠ 0))]
    simp
  unfold secondSeries
  rw [tsum_congr hterm, tsum_zero]

theorem statement_zero : statement 0 := by
  norm_num [statement]

/-! ## The bilateral triangular theta factor -/

noncomputable def triangularBilateralTerm (q : ℂ) (j : ℤ) : ℂ :=
  q ^ (j ^ 2 + j)

noncomputable def triangularBilateralSeries (q : ℂ) : ℂ :=
  ∑' j : ℤ, triangularBilateralTerm q j

private theorem triangularBilateralTerm_natCast (q : ℂ) (n : ℕ) :
    triangularBilateralTerm q (n : ℤ) =
      PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2) n := by
  unfold triangularBilateralTerm PartII.Chapter01.Entry_1_6_6.psiTerm
  rw [show (n : ℤ) ^ 2 + (n : ℤ) =
      ((n ^ 2 + n : ℕ) : ℤ) by norm_num,
    zpow_natCast, ← pow_mul]
  congr 1
  rw [RNotesQseries.two_mul_triangular]
  ring

private theorem triangularBilateralTerm_negSucc (q : ℂ) (n : ℕ) :
    triangularBilateralTerm q (Int.negSucc n) =
      PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2) n := by
  rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
  unfold triangularBilateralTerm PartII.Chapter01.Entry_1_6_6.psiTerm
  rw [show (-((n + 1 : ℕ) : ℤ)) ^ 2 + (-((n + 1 : ℕ) : ℤ)) =
      ((n ^ 2 + n : ℕ) : ℤ) by norm_num; ring,
    zpow_natCast, ← pow_mul]
  congr 1
  rw [RNotesQseries.two_mul_triangular]
  ring

theorem psiSquareTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hs := summable_thetaNatTerm (q ^ 2) (q ^ 2) hq2
  apply hs.congr
  intro n
  unfold thetaNatTerm PartII.Chapter01.Entry_1_6_6.psiTerm
  rw [← pow_add]
  congr 1
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add]
  omega

theorem triangularBilateralTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (triangularBilateralTerm q) := by
  have hpsi := psiSquareTerm_summable q hq
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2))
      (PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2))) :=
    hpsi.int_rec hpsi
  apply hrec.congr
  intro j
  cases j with
  | ofNat n => exact (triangularBilateralTerm_natCast q n).symm
  | negSucc n => exact (triangularBilateralTerm_negSucc q n).symm

theorem triangularBilateralSeries_eq_two_psi (q : ℂ)
    (hq : chapterDomain q) :
    triangularBilateralSeries q = 2 * psi (q ^ 2) := by
  have hpsi := psiSquareTerm_summable q hq
  have hterms : triangularBilateralTerm q =
      Int.rec (motive := fun _ => ℂ)
        (PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2))
        (PartII.Chapter01.Entry_1_6_6.psiTerm (q ^ 2)) := by
    funext j
    cases j with
    | ofNat n => exact triangularBilateralTerm_natCast q n
    | negSucc n => exact triangularBilateralTerm_negSucc q n
  unfold triangularBilateralSeries psi PartII.Chapter01.Entry_1_6_6.psi
  rw [hterms, tsum_int_rec hpsi hpsi]
  ring

/-! ## Pairing the odd outer Lambert factor -/

noncomputable def oddOuterTerm (q : ℂ) (k : ℤ) : ℂ :=
  q ^ ((k + 1) ^ 2) / (1 + q ^ (2 * k + 1))

noncomputable def oddOuterSeries (q : ℂ) : ℂ :=
  ∑' k : ℤ, oddOuterTerm q k

private theorem oddOuterTerm_natCast (q : ℂ) (n : ℕ) :
    oddOuterTerm q (n : ℤ) = secondTerm q n := by
  unfold oddOuterTerm secondTerm
  have hnum : ((n : ℤ) + 1) ^ 2 = (((n + 1) ^ 2 : ℕ) : ℤ) := by
    norm_num
  have hden : 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) := by
    norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]

private theorem oddOuterTerm_negSucc (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    oddOuterTerm q (Int.negSucc n) = secondTerm q n := by
  rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
  unfold oddOuterTerm secondTerm
  rw [show (-((n + 1 : ℕ) : ℤ) + 1) ^ 2 = (n : ℤ) ^ 2 by
      norm_num,
    show 2 * (-((n + 1 : ℕ) : ℤ)) + 1 = -(2 * (n : ℤ) + 1) by
      norm_num; ring,
    ← zpow_natCast q ((n + 1) ^ 2),
    ← zpow_natCast q (2 * n + 1), zpow_neg]
  have hqpow : q ^ (2 * (n : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq0
  field_simp [hqpow]
  congr 1
  rw [← zpow_add₀ hq0]
  congr 1
  norm_num
  ring
  rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by norm_num,
    zpow_natCast]
  ring

theorem oddOuterTerm_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (oddOuterTerm q) := by
  have hsecond := secondTerm_summable q hq
  have hrec : Summable (Int.rec (motive := fun _ => ℂ)
      (secondTerm q) (secondTerm q)) := hsecond.int_rec hsecond
  apply hrec.congr
  intro k
  cases k with
  | ofNat n => exact (oddOuterTerm_natCast q n).symm
  | negSucc n => exact (oddOuterTerm_negSucc q hq0 n).symm

theorem oddOuterSeries_eq_two_secondSeries (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    oddOuterSeries q = 2 * secondSeries q := by
  have hsecond := secondTerm_summable q hq
  have hterms : oddOuterTerm q =
      Int.rec (motive := fun _ => ℂ) (secondTerm q) (secondTerm q) := by
    funext k
    cases k with
    | ofNat n => exact oddOuterTerm_natCast q n
    | negSucc n => exact oddOuterTerm_negSucc q hq0 n
  unfold oddOuterSeries secondSeries
  rw [hterms, tsum_int_rec hsecond hsecond]
  ring

/-! ## Root-free form of the source auxiliary sum -/

private theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

private theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1 <;> (try rfl)
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem thetaInteger_sum (n : ℤ) :
    thetaForwardInteger n + thetaBackwardInteger n = n ^ 2 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

private theorem thetaForwardInteger_even (k : ℤ) :
    thetaForwardInteger (2 * k) = 2 * k ^ 2 + k := by
  nlinarith [two_mul_thetaForwardInteger (2 * k)]

private theorem thetaForwardInteger_odd (k : ℤ) :
    thetaForwardInteger (2 * k + 1) = 2 * k ^ 2 + 3 * k + 1 := by
  nlinarith [two_mul_thetaForwardInteger (2 * k + 1)]

/-- The two quarter-power factors in the source multiply to this
integer-power kernel. -/
noncomputable def sourceSKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ p.1 *
    q ^ (p.2 ^ 2 + p.2 * p.1 + thetaForwardInteger p.1) /
      (1 + q ^ p.1)

noncomputable def sourceS (q : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, sourceSKernel q p

noncomputable def squareBilateralTerm (q : ℂ) (j : ℤ) : ℂ :=
  q ^ (j ^ 2)

noncomputable def evenSeparatedKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  literalFirstTerm q p.1 * squareBilateralTerm q p.2

noncomputable def oddSeparatedKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  -(oddOuterTerm q p.1 * triangularBilateralTerm q p.2)

def sourceAffineEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv := by rintro ⟨k, m⟩; ext <;> simp
  right_inv := by rintro ⟨k, j⟩; ext <;> simp

theorem sourceSKernel_even (q : ℂ) (hq0 : q ≠ 0) (k m : ℤ) :
    sourceSKernel q (2 * k, m) =
      evenSeparatedKernel q (sourceAffineEquiv (k, m)) := by
  have hsign : (-1 : ℂ) ^ (2 * k) = 1 := by
    have heven : Even (2 * k) := ⟨k, by ring⟩
    simp [neg_one_zpow_eq_ite, heven]
  change (-1 : ℂ) ^ (2 * k) *
      q ^ (m ^ 2 + m * (2 * k) + thetaForwardInteger (2 * k)) /
        (1 + q ^ (2 * k)) =
    literalFirstTerm q k * squareBilateralTerm q (m + k)
  unfold squareBilateralTerm literalFirstTerm
  rw [hsign, one_mul, thetaForwardInteger_even]
  rw [show m ^ 2 + m * (2 * k) + (2 * k ^ 2 + k) =
      (k ^ 2 + k) + (m + k) ^ 2 by ring,
    zpow_add₀ hq0]
  ring_nf

theorem sourceSKernel_odd (q : ℂ) (hq0 : q ≠ 0) (k m : ℤ) :
    sourceSKernel q (2 * k + 1, m) =
      oddSeparatedKernel q (sourceAffineEquiv (k, m)) := by
  have hsign : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    have hodd : ¬Even (2 * k + 1) := by
      rintro ⟨j, hj⟩
      omega
    simp [neg_one_zpow_eq_ite, hodd]
  change (-1 : ℂ) ^ (2 * k + 1) *
      q ^ (m ^ 2 + m * (2 * k + 1) +
        thetaForwardInteger (2 * k + 1)) /
        (1 + q ^ (2 * k + 1)) =
    -(oddOuterTerm q k * triangularBilateralTerm q (m + k))
  unfold oddOuterTerm triangularBilateralTerm
  rw [hsign, thetaForwardInteger_odd]
  rw [show m ^ 2 + m * (2 * k + 1) + (2 * k ^ 2 + 3 * k + 1) =
      (k + 1) ^ 2 + ((m + k) ^ 2 + (m + k)) by ring,
    zpow_add₀ hq0]
  ring_nf

theorem ramanujanThetaTerm_self_eq_square (q : ℂ) (hq0 : q ≠ 0)
    (j : ℤ) :
    ramanujanThetaTerm q q j = squareBilateralTerm q j := by
  unfold ramanujanThetaTerm squareBilateralTerm
  rw [← zpow_natCast q (thetaForwardExponent j),
    thetaForwardExponent_cast,
    ← zpow_natCast q (thetaBackwardExponent j),
    thetaBackwardExponent_cast,
    ← zpow_add₀ hq0, thetaInteger_sum]

theorem squareBilateralTerm_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (squareBilateralTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have htheta : Summable (ramanujanThetaTerm q q) := by
    apply thetaSummable_of_norm_mul_lt_one q q
    simpa [pow_two] using hq2
  exact htheta.congr fun j => ramanujanThetaTerm_self_eq_square q hq0 j

theorem squareBilateralSeries_eq_phi (q : ℂ) (hq0 : q ≠ 0) :
    (∑' j : ℤ, squareBilateralTerm q j) = phi q := by
  unfold phi ramanujanTheta
  exact tsum_congr fun j => (ramanujanThetaTerm_self_eq_square q hq0 j).symm

theorem evenSeparatedKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (evenSeparatedKernel q) := by
  have hfirst := literalFirstTerm_summable q hq hq0
  have hsquare := squareBilateralTerm_summable q hq hq0
  have hmajor : Summable (fun p : ℤ × ℤ =>
      ‖literalFirstTerm q p.1‖ * ‖squareBilateralTerm q p.2‖) :=
    hfirst.norm.mul_of_nonneg hsquare.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  intro p
  simp [evenSeparatedKernel]

theorem oddSeparatedKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (oddSeparatedKernel q) := by
  have houter := oddOuterTerm_summable q hq hq0
  have htriangular := triangularBilateralTerm_summable q hq
  have hmajor : Summable (fun p : ℤ × ℤ =>
      ‖oddOuterTerm q p.1‖ * ‖triangularBilateralTerm q p.2‖) :=
    houter.norm.mul_of_nonneg htriangular.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  intro p
  simp [oddSeparatedKernel]

noncomputable def rawEvenSKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  sourceSKernel q (2 * p.1, p.2)

noncomputable def rawOddSKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  sourceSKernel q (2 * p.1 + 1, p.2)

theorem rawEvenSKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (rawEvenSKernel q) := by
  have htransport :=
    (sourceAffineEquiv.summable_iff (f := evenSeparatedKernel q)).mpr
      (evenSeparatedKernel_summable q hq hq0)
  apply htransport.congr
  rintro ⟨k, m⟩
  simpa [rawEvenSKernel, Function.comp_def] using
    (sourceSKernel_even q hq0 k m).symm

theorem rawOddSKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (rawOddSKernel q) := by
  have htransport :=
    (sourceAffineEquiv.summable_iff (f := oddSeparatedKernel q)).mpr
      (oddSeparatedKernel_summable q hq hq0)
  apply htransport.congr
  rintro ⟨k, m⟩
  simpa [rawOddSKernel, Function.comp_def] using
    (sourceSKernel_odd q hq0 k m).symm

/-- Parity in the source's outer integer coordinate. -/
noncomputable def sourceParityEquiv :
    ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ (ℤ × ℤ) :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl p => (2 * p.1, p.2)
      | Sum.inr p => (2 * p.1 + 1, p.2))
    ⟨by
      intro x y hxy
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              apply congrArg Sum.inl
              ext
              · have h := congrArg Prod.fst hxy
                dsimp at h
                omega
              · have h := congrArg Prod.snd hxy
                dsimp at h
                exact h
          | inr y =>
              have h := congrArg Prod.fst hxy
              dsimp at h
              omega
      | inr x =>
          cases y with
          | inl y =>
              have h := congrArg Prod.fst hxy
              dsimp at h
              omega
          | inr y =>
              apply congrArg Sum.inr
              ext
              · have h := congrArg Prod.fst hxy
                dsimp at h
                omega
              · have h := congrArg Prod.snd hxy
                dsimp at h
                exact h,
    by
      rintro ⟨n, m⟩
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨Sum.inl (k, m), ?_⟩
        dsimp
        ext <;> omega
      · refine ⟨Sum.inr (k, m), ?_⟩
        dsimp
        ext <;> omega⟩

theorem sourceSKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (sourceSKernel q) := by
  have he := rawEvenSKernel_summable q hq hq0
  have ho := rawOddSKernel_summable q hq hq0
  let f : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → ℂ :=
    Sum.elim (rawEvenSKernel q) (rawOddSKernel q)
  have hsum : Summable f := by
    have hleft : HasSum (f ∘ Sum.inl) (∑' p, rawEvenSKernel q p) := by
      simpa [f, Function.comp_def] using he.hasSum
    have hright : HasSum (f ∘ Sum.inr) (∑' p, rawOddSKernel q p) := by
      simpa [f, Function.comp_def] using ho.hasSum
    exact (hleft.sum hright).summable
  have hcomp : Summable (sourceSKernel q ∘ sourceParityEquiv) := by
    apply hsum.congr
    intro x
    cases x <;> rfl
  exact (sourceParityEquiv.summable_iff (f := sourceSKernel q)).mp hcomp

theorem rawEvenSKernel_sum (q : ℂ) (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℤ, rawEvenSKernel q p) =
      ∑' p : ℤ × ℤ, evenSeparatedKernel q p := by
  calc
    (∑' p : ℤ × ℤ, rawEvenSKernel q p) =
        ∑' p : ℤ × ℤ, evenSeparatedKernel q (sourceAffineEquiv p) := by
      apply tsum_congr
      rintro ⟨k, m⟩
      exact sourceSKernel_even q hq0 k m
    _ = ∑' p : ℤ × ℤ, evenSeparatedKernel q p :=
      sourceAffineEquiv.tsum_eq (evenSeparatedKernel q)

theorem rawOddSKernel_sum (q : ℂ) (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℤ, rawOddSKernel q p) =
      ∑' p : ℤ × ℤ, oddSeparatedKernel q p := by
  calc
    (∑' p : ℤ × ℤ, rawOddSKernel q p) =
        ∑' p : ℤ × ℤ, oddSeparatedKernel q (sourceAffineEquiv p) := by
      apply tsum_congr
      rintro ⟨k, m⟩
      exact sourceSKernel_odd q hq0 k m
    _ = ∑' p : ℤ × ℤ, oddSeparatedKernel q p :=
      sourceAffineEquiv.tsum_eq (oddSeparatedKernel q)

theorem sourceS_eq_separated (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    sourceS q =
      (∑' p : ℤ × ℤ, evenSeparatedKernel q p) +
        ∑' p : ℤ × ℤ, oddSeparatedKernel q p := by
  have he := rawEvenSKernel_summable q hq hq0
  have ho := rawOddSKernel_summable q hq hq0
  let f : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → ℂ :=
    Sum.elim (rawEvenSKernel q) (rawOddSKernel q)
  have hsum :
      (∑' x, f x) =
        (∑' p, rawEvenSKernel q p) + ∑' p, rawOddSKernel q p := by
    have hleft : HasSum (f ∘ Sum.inl) (∑' p, rawEvenSKernel q p) := by
      simpa [f, Function.comp_def] using he.hasSum
    have hright : HasSum (f ∘ Sum.inr) (∑' p, rawOddSKernel q p) := by
      simpa [f, Function.comp_def] using ho.hasSum
    exact (hleft.sum hright).tsum_eq
  unfold sourceS
  calc
    (∑' p : ℤ × ℤ, sourceSKernel q p) =
        ∑' x, sourceSKernel q (sourceParityEquiv x) := by
      exact (sourceParityEquiv.tsum_eq (sourceSKernel q)).symm
    _ = ∑' x, f x := by
      apply tsum_congr
      intro x
      cases x <;> rfl
    _ = (∑' p, rawEvenSKernel q p) + ∑' p, rawOddSKernel q p := hsum
    _ = _ := by rw [rawEvenSKernel_sum q hq0, rawOddSKernel_sum q hq0]

theorem evenSeparatedKernel_sum (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℤ, evenSeparatedKernel q p) =
      literalFirstSeries q * phi q := by
  have hkernel := evenSeparatedKernel_summable q hq hq0
  calc
    (∑' p : ℤ × ℤ, evenSeparatedKernel q p) =
        ∑' k : ℤ, ∑' j : ℤ,
          literalFirstTerm q k * squareBilateralTerm q j := by
      simpa [evenSeparatedKernel] using hkernel.tsum_prod
    _ = ∑' k : ℤ,
        literalFirstTerm q k * (∑' j : ℤ, squareBilateralTerm q j) := by
      apply tsum_congr
      intro k
      rw [tsum_mul_left]
    _ = (∑' k : ℤ, literalFirstTerm q k) *
        (∑' j : ℤ, squareBilateralTerm q j) := by
      rw [tsum_mul_right]
    _ = literalFirstSeries q * phi q := by
      rw [squareBilateralSeries_eq_phi q hq0]
      rfl

theorem oddSeparatedKernel_sum (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    (∑' p : ℤ × ℤ, oddSeparatedKernel q p) =
      -(oddOuterSeries q * triangularBilateralSeries q) := by
  have hkernel := oddSeparatedKernel_summable q hq hq0
  have hpositive : Summable (fun p : ℤ × ℤ =>
      oddOuterTerm q p.1 * triangularBilateralTerm q p.2) := by
    apply hkernel.neg.congr
    intro p
    simp [oddSeparatedKernel]
  have hfactor :
      (∑' p : ℤ × ℤ,
          oddOuterTerm q p.1 * triangularBilateralTerm q p.2) =
        oddOuterSeries q * triangularBilateralSeries q := by
    calc
      (∑' p : ℤ × ℤ,
          oddOuterTerm q p.1 * triangularBilateralTerm q p.2) =
          ∑' k : ℤ, ∑' j : ℤ,
            oddOuterTerm q k * triangularBilateralTerm q j := by
        simpa using hpositive.tsum_prod
      _ = ∑' k : ℤ,
          oddOuterTerm q k *
            (∑' j : ℤ, triangularBilateralTerm q j) := by
        apply tsum_congr
        intro k
        rw [tsum_mul_left]
      _ = (∑' k : ℤ, oddOuterTerm q k) *
          (∑' j : ℤ, triangularBilateralTerm q j) := by
        rw [tsum_mul_right]
      _ = oddOuterSeries q * triangularBilateralSeries q := rfl
  rw [show oddSeparatedKernel q = fun p : ℤ × ℤ =>
      -(oddOuterTerm q p.1 * triangularBilateralTerm q p.2) by
        funext p
        simp [oddSeparatedKernel],
    tsum_neg, hfactor]

/-- The parity calculation in the source, after combining its two
quarter-power monomials into the integer-power kernel. -/
theorem sourceS_eq_sourceHalf (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    sourceS q =
      phi q * literalFirstSeries q -
        4 * psi (q ^ 2) * secondSeries q := by
  rw [sourceS_eq_separated q hq hq0,
    evenSeparatedKernel_sum q hq hq0,
    oddSeparatedKernel_sum q hq hq0,
    oddOuterSeries_eq_two_secondSeries q hq hq0,
    triangularBilateralSeries_eq_two_psi q hq]
  ring

/-! ## The affine form used in equation (3.6.6) -/

noncomputable def outerTerm (q : ℂ) (m : ℤ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ thetaBackwardInteger m

noncomputable def innerTerm (q : ℂ) (m n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (thetaForwardInteger n + m) /
    (q ^ m + q ^ n)

noncomputable def innerSeries (q : ℂ) (m : ℤ) : ℂ :=
  ∑' n : ℤ, innerTerm q m n

theorem innerTerm_eq_entry122_term
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (m n : ℤ) :
    innerTerm q m n =
      PartI.Chapter12.Entry_12_2_2.term q (-(q ^ (-m))) n := by
  have hqm0 : q ^ m ≠ 0 := zpow_ne_zero m hq0
  have hden0 : 1 + q ^ (n - m) ≠ 0 :=
    one_add_zpow_ne_zero q hq hq0 (n - m)
  have hnum :
      q ^ (thetaForwardInteger n + m) =
        q ^ thetaForwardInteger n * q ^ m := by
    rw [zpow_add₀ hq0]
  have hden :
      q ^ m + q ^ n = q ^ m * (1 + q ^ (n - m)) := by
    rw [show n = m + (n - m) by ring, zpow_add₀ hq0]
    ring
  have hprod : q ^ (-m) * q ^ n = q ^ (n - m) := by
    rw [← zpow_add₀ hq0]
    congr 1
    ring
  have hentryDen :
      1 - (-(q ^ (-m))) * q ^ n = 1 + q ^ (n - m) := by
    calc
      1 - (-(q ^ (-m))) * q ^ n = 1 + q ^ (-m) * q ^ n := by ring
      _ = 1 + q ^ (n - m) := by rw [hprod]
  unfold innerTerm PartI.Chapter12.Entry_12_2_2.term
  rw [hnum, hden, hentryDen]
  rw [← zpow_natCast, thetaForwardExponent_cast]
  field_simp [hqm0, hden0]

theorem innerSeries_eq_entry122_series
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (m : ℤ) :
    innerSeries q m =
      PartI.Chapter12.Entry_12_2_2.series q (-(q ^ (-m))) := by
  unfold innerSeries PartI.Chapter12.Entry_12_2_2.series
  exact tsum_congr fun n => innerTerm_eq_entry122_term q hq hq0 m n

noncomputable def cauchyKernel (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  outerTerm q p.1 * innerTerm q p.1 p.2

def sourceToCauchyEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv := by rintro ⟨n, m⟩; ext <;> simp
  right_inv := by rintro ⟨m, n⟩; ext <;> simp

private theorem thetaAffineExponent (n m : ℤ) :
    thetaBackwardInteger m + thetaForwardInteger (n + m) =
      m ^ 2 + m * n + thetaForwardInteger n := by
  nlinarith [two_mul_thetaBackwardInteger m,
    two_mul_thetaForwardInteger (n + m),
    two_mul_thetaForwardInteger n]

private theorem negOneZpow_mul_shift (n m : ℤ) :
    (-1 : ℂ) ^ m * (-1 : ℂ) ^ (n + m) = (-1 : ℂ) ^ n := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have heven : Even (m + (n + m) - n) := ⟨m, by ring⟩
  rw [show m + (n + m) = n + (m + (n + m) - n) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp [neg_one_zpow_eq_ite, heven]

theorem sourceSKernel_eq_cauchyKernel (q : ℂ) (hq0 : q ≠ 0)
    (n m : ℤ) :
    sourceSKernel q (n, m) =
      cauchyKernel q (sourceToCauchyEquiv (n, m)) := by
  change (-1 : ℂ) ^ n *
      q ^ (m ^ 2 + m * n + thetaForwardInteger n) /
        (1 + q ^ n) =
    (outerTerm q m * innerTerm q m (n + m))
  unfold outerTerm innerTerm
  rw [show (-1 : ℂ) ^ m * q ^ thetaBackwardInteger m *
      ((-1 : ℂ) ^ (n + m) *
        q ^ (thetaForwardInteger (n + m) + m) /
          (q ^ m + q ^ (n + m))) =
      ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (n + m)) *
        (q ^ thetaBackwardInteger m *
          q ^ (thetaForwardInteger (n + m) + m)) /
            (q ^ m + q ^ (n + m)) by ring]
  rw [negOneZpow_mul_shift]
  rw [← zpow_add₀ hq0]
  rw [show thetaBackwardInteger m +
      (thetaForwardInteger (n + m) + m) =
        (m ^ 2 + m * n + thetaForwardInteger n) + m by
      rw [← thetaAffineExponent n m]; ring]
  rw [zpow_add₀ hq0]
  rw [show q ^ m + q ^ (n + m) = q ^ m * (1 + q ^ n) by
    rw [show n + m = m + n by ring, zpow_add₀ hq0]; ring]
  have hqm : q ^ m ≠ 0 := zpow_ne_zero _ hq0
  field_simp [hqm]
  have hpow :
      q ^ (m ^ 2 + m * n) * q ^ thetaForwardInteger n * q ^ m =
        q ^ (m ^ 2 + m * n + thetaForwardInteger n + m) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
  rw [hpow]

theorem cauchyKernel_summable (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    Summable (cauchyKernel q) := by
  have hs := sourceSKernel_summable q hq hq0
  have hcomp : Summable (cauchyKernel q ∘ sourceToCauchyEquiv) := by
    apply hs.congr
    rintro ⟨n, m⟩
    exact sourceSKernel_eq_cauchyKernel q hq0 n m
  exact (sourceToCauchyEquiv.summable_iff (f := cauchyKernel q)).mp hcomp

theorem sourceS_eq_cauchyKernel_tsum (q : ℂ) (hq0 : q ≠ 0) :
    sourceS q = ∑' p : ℤ × ℤ, cauchyKernel q p := by
  unfold sourceS
  calc
    (∑' p : ℤ × ℤ, sourceSKernel q p) =
        ∑' p : ℤ × ℤ, cauchyKernel q (sourceToCauchyEquiv p) := by
      apply tsum_congr
      rintro ⟨n, m⟩
      exact sourceSKernel_eq_cauchyKernel q hq0 n m
    _ = ∑' p : ℤ × ℤ, cauchyKernel q p :=
      sourceToCauchyEquiv.tsum_eq (cauchyKernel q)

theorem sourceS_eq_outer_inner (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    sourceS q = ∑' m : ℤ, outerTerm q m * innerSeries q m := by
  rw [sourceS_eq_cauchyKernel_tsum q hq0]
  have hkernel := cauchyKernel_summable q hq hq0
  calc
    (∑' p : ℤ × ℤ, cauchyKernel q p) =
        ∑' m : ℤ, ∑' n : ℤ, outerTerm q m * innerTerm q m n := by
      simpa [cauchyKernel] using hkernel.tsum_prod
    _ = ∑' m : ℤ, outerTerm q m * innerSeries q m := by
      apply tsum_congr
      intro m
      rw [tsum_mul_left]
      rfl

private theorem shiftedProduct_nat
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammerInfinity (-(q ^ (-(n : ℤ)))) q *
        qPochhammerInfinity (-(q ^ ((n : ℤ) + 1))) q =
      2 * q ^ (-thetaForwardInteger (n : ℤ)) *
        (qPochhammerInfinity (-q) q) ^ 2 := by
  have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
  have hnegNat : q ^ (-(n : ℤ)) = q⁻¹ ^ n := by
    simp [zpow_neg, zpow_natCast, inv_pow]
  have htailNeg :
      (-(q ^ (-(n : ℤ)))) * q ^ n = (-1 : ℂ) := by
    rw [hnegNat]
    calc
      -(q⁻¹ ^ n) * q ^ n = -((q ^ n)⁻¹ * q ^ n) := by
        rw [inv_pow, neg_mul]
      _ = -1 := by rw [inv_mul_cancel₀ hqn0]
  have htailPos :
      (-q) * q ^ n = -(q ^ ((n : ℤ) + 1)) := by
    rw [zpow_add₀ hq0, zpow_natCast, zpow_one]
    ring
  have hthetaNat :
      thetaForwardInteger (n : ℤ) =
        ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    calc
      thetaForwardInteger (n : ℤ) =
          ((thetaForwardExponent (n : ℤ) : ℕ) : ℤ) :=
        (thetaForwardExponent_cast (n : ℤ)).symm
      _ = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
        rw [thetaForwardExponent_natCast]
  have htriPower :
      q⁻¹ ^ (n * (n + 1) / 2) =
        q ^ (-thetaForwardInteger (n : ℤ)) := by
    rw [hthetaNat, zpow_neg, zpow_natCast]
    exact inv_pow q (n * (n + 1) / 2)
  have hparam :
      -(q ^ (-(n : ℤ))) = (-1 : ℂ) * q⁻¹ ^ n := by
    rw [hnegNat]
    ring
  have hrev :
      Upstream.finiteQPoch (-(q ^ (-(n : ℤ)))) q n =
        q ^ (-thetaForwardInteger (n : ℤ)) *
          Upstream.finiteQPoch (-q) q n := by
    calc
      Upstream.finiteQPoch (-(q ^ (-(n : ℤ)))) q n =
          Upstream.finiteQPoch ((-1 : ℂ) * q⁻¹ ^ n) q n := by
        rw [hparam]
      _ = (-(-1 : ℂ)) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
            Upstream.finiteQPoch (q / (-1 : ℂ)) q n :=
        PartII.Chapter03.Entry_3_4_1.finiteQPoch_reverse
          (-1) q (by norm_num) hq0 n
      _ = q ^ (-thetaForwardInteger (n : ℤ)) *
            Upstream.finiteQPoch (-q) q n := by
        rw [htriPower]
        norm_num only [neg_neg, one_pow, one_mul]
        rw [show q / (-1 : ℂ) = -q by ring]
  have hsplitNeg :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-(q ^ (-(n : ℤ)))) q hq n
  rw [htailNeg] at hsplitNeg
  have hsplitPos :=
    qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
  rw [htailPos] at hsplitPos
  have hone :
      qPochhammerInfinity (-1) q =
        2 * qPochhammerInfinity (-q) q := by
    have h := qPochhammerInfinity_eq_finite_mul_shift (-1) q hq 1
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    simpa [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero] using h
  calc
    qPochhammerInfinity (-(q ^ (-(n : ℤ)))) q *
          qPochhammerInfinity (-(q ^ ((n : ℤ) + 1))) q =
        (Upstream.finiteQPoch (-(q ^ (-(n : ℤ)))) q n *
            qPochhammerInfinity (-1) q) *
          qPochhammerInfinity (-(q ^ ((n : ℤ) + 1))) q := by
      rw [hsplitNeg]
    _ = (q ^ (-thetaForwardInteger (n : ℤ)) *
            Upstream.finiteQPoch (-q) q n *
            qPochhammerInfinity (-1) q) *
          qPochhammerInfinity (-(q ^ ((n : ℤ) + 1))) q := by
      rw [hrev]
    _ = q ^ (-thetaForwardInteger (n : ℤ)) *
          qPochhammerInfinity (-1) q *
          (Upstream.finiteQPoch (-q) q n *
            qPochhammerInfinity (-(q ^ ((n : ℤ) + 1))) q) := by
      ring
    _ = q ^ (-thetaForwardInteger (n : ℤ)) *
          qPochhammerInfinity (-1) q *
          qPochhammerInfinity (-q) q := by
      rw [← hsplitPos]
    _ = q ^ (-thetaForwardInteger (n : ℤ)) *
          (2 * qPochhammerInfinity (-q) q) *
          qPochhammerInfinity (-q) q := by
      rw [hone]
    _ = 2 * q ^ (-thetaForwardInteger (n : ℤ)) *
          (qPochhammerInfinity (-q) q) ^ 2 := by
      ring

theorem shiftedProduct
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ) :
    qPochhammerInfinity (-(q ^ (-m))) q *
        qPochhammerInfinity (-(q ^ (m + 1))) q =
      2 * q ^ (-thetaForwardInteger m) *
        (qPochhammerInfinity (-q) q) ^ 2 := by
  cases m with
  | ofNat n =>
      simpa using shiftedProduct_nat q hq hq0 n
  | negSucc n =>
      have hneg : -(Int.negSucc n) = (n : ℤ) + 1 := by omega
      have hsucc : Int.negSucc n + 1 = -(n : ℤ) := by omega
      have htheta :
          thetaForwardInteger (Int.negSucc n) =
            thetaForwardInteger (n : ℤ) := by
        have hn : Int.negSucc n = -((n : ℤ) + 1) := by omega
        rw [hn]
        unfold thetaForwardInteger
        congr 1
        ring
      rw [hneg, hsucc, htheta]
      simpa [mul_comm] using shiftedProduct_nat q hq hq0 n

/-! ## Evaluation of the affine form -/

theorem innerSeries_closed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (m : ℤ) :
    innerSeries q m =
      (qPochhammerInfinity q q ^ 2 /
        (2 * (qPochhammerInfinity (-q) q) ^ 2)) *
        q ^ thetaForwardInteger m := by
  rw [innerSeries_eq_entry122_series q hq hq0 m,
    PartI.Chapter12.Entry_12_2_2.series_neg_q_neg_zpow q hq hq0 m,
    PartI.Chapter12.Entry_12_2_2.series_neg_one_product q hq hq0]
  ring

private theorem signedSquareSeries_eq_phiNeg
    (q : ℂ) (hq0 : q ≠ 0) :
    (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m ^ 2)) =
      PartII.Chapter01.Entry_1_4_9.phiNeg q := by
  rw [PartII.Chapter01.Entry_1_4_9.phiNeg, ramanujanTheta]
  apply tsum_congr
  intro m
  symm
  simpa [thetaInteger_sum] using
    (Entry_3_5_1.ramanujanThetaTerm_neg_powers q hq0 1 1 m)

private theorem two_outer_inner_eq_phiNeg_cube
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    2 * ∑' m : ℤ, outerTerm q m * innerSeries q m =
      PartII.Chapter01.Entry_1_4_9.phiNeg q ^ 3 := by
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  calc
    2 * ∑' m : ℤ, outerTerm q m * innerSeries q m =
        ∑' m : ℤ, 2 * (outerTerm q m * innerSeries q m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℤ,
          (qPochhammerInfinity q q ^ 2 /
            (qPochhammerInfinity (-q) q) ^ 2) *
            ((-1 : ℂ) ^ m * q ^ (m ^ 2)) := by
      apply tsum_congr
      intro m
      rw [innerSeries_closed q hq hq0 m]
      unfold outerTerm
      have hpower :
          q ^ thetaBackwardInteger m * q ^ thetaForwardInteger m =
            q ^ (m ^ 2) := by
        rw [← zpow_add₀ hq0]
        rw [show
          thetaBackwardInteger m + thetaForwardInteger m = m ^ 2 by
            simpa [add_comm] using thetaInteger_sum m]
      rw [show
          (-1 : ℂ) ^ m * q ^ thetaBackwardInteger m *
              (qPochhammerInfinity q q ^ 2 /
                  (2 * qPochhammerInfinity (-q) q ^ 2) *
                q ^ thetaForwardInteger m) =
            (qPochhammerInfinity q q ^ 2 /
                (2 * qPochhammerInfinity (-q) q ^ 2)) *
              ((-1 : ℂ) ^ m *
                (q ^ thetaBackwardInteger m *
                  q ^ thetaForwardInteger m)) by ring,
        hpower]
      field_simp [hneg]
    _ = (qPochhammerInfinity q q ^ 2 /
          (qPochhammerInfinity (-q) q) ^ 2) *
          (∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m ^ 2)) := by
      rw [tsum_mul_left]
    _ = (qPochhammerInfinity q q ^ 2 /
          (qPochhammerInfinity (-q) q) ^ 2) *
          PartII.Chapter01.Entry_1_4_9.phiNeg q := by
      rw [signedSquareSeries_eq_phiNeg q hq0]
    _ = PartII.Chapter01.Entry_1_4_9.phiNeg q ^ 3 := by
      rw [PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]
      field_simp [hneg]

theorem two_sourceS_eq_phi_neg_cube
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    2 * sourceS q = phi (-q) ^ 3 := by
  rw [sourceS_eq_outer_inner q hq hq0]
  calc
    2 * (∑' m : ℤ, outerTerm q m * innerSeries q m) =
        PartII.Chapter01.Entry_1_4_9.phiNeg q ^ 3 :=
      two_outer_inner_eq_phiNeg_cube q hq hq0
    _ = phi (-q) ^ 3 := by rfl

theorem literalIdentity
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    literalStatement q := by
  unfold literalStatement
  calc
    phi q * (2 * literalFirstSeries q) -
          8 * psi (q ^ 2) * secondSeries q =
        2 * sourceS q := by
      rw [sourceS_eq_sourceHalf q hq hq0]
      ring
    _ = phi (-q) ^ 3 := two_sourceS_eq_phi_neg_cube q hq hq0

theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · exact (statement_iff_literalStatement q hq hq0).2
      (literalIdentity q hq hq0)

end RNotes.PartII.Chapter03.Entry_3_6_4


