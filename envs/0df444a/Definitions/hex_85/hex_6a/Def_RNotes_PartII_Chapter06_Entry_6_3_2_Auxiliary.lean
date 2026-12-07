-- Prove2me | Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
-- name    : RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T16:25:08.299768+00:00
-- url     : https://prove2.me/theorems/856ad898-dcda-562a-8a74-fa0c57618610
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_2_Auxiliary
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary of the rnote repository at 1c2af71d.

import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_8e.hex_a9.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Coefficients

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Entry 9.4.1 auxiliary identity used in Part II, Entry 6.3.2

The printed proof of Part II, Entry 6.3.2 invokes Entry 9.4.1 of Part I:

```text
 sum n>=0 (-1)^n a^(2*n) q^(n(n+1)/2) / (-a*q;q)_n
   = sum n>=0 a^(3*n) q^(n(3*n+1)/2)
       (1-a^2*q^(2*n+1)).
```

The finite denominator can vanish on the chapter disk.  This file proves
the corresponding product-tail continuation.  Locally the identity is the
polynomial endpoint of Rogers--Fine with `c=a^2*q`, `b=-a*q`, and `Q=q`.
An elementary q-difference certificate then propagates the result from a
small shifted parameter back to arbitrary `a`, including all product zeros.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary

open RNotes Filter Topology
open scoped BigOperators

noncomputable section

abbrev chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- Regularity of the finite denominator in Part I, Entry 9.4.1. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch (-a * q) q n ≠ 0

/-- The quotient summand in Part I, Entry 9.4.1. -/
noncomputable def literalLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) *
    q ^ RNotesQseries.triangular n /
      Upstream.finiteQPoch (-a * q) q n

noncomputable def literalLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a q n

/-- The exponent `n(3n+1)/2`, written without natural-number division. -/
def partialThetaExponent (n : ℕ) : ℕ :=
  RNotesQseries.triangular n + n ^ 2

theorem partialThetaExponent_eq_printed (n : ℕ) :
    partialThetaExponent n = n * (3 * n + 1) / 2 := by
  have htri := RNotesQseries.two_mul_triangular n
  have h : n * (3 * n + 1) = 2 * partialThetaExponent n := by
    unfold partialThetaExponent
    nlinarith
  rw [h]
  omega

/-- The denominator-free partial-theta summand. -/
noncomputable def partialThetaTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) * q ^ partialThetaExponent n *
    (1 - a ^ 2 * q ^ (2 * n + 1))

noncomputable def partialThetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, partialThetaTerm a q n

/-- The infinite product clearing every finite quotient on the left. -/
noncomputable def clearingProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) q

/-- The complementary tail after the first `n` denominator factors. -/
noncomputable def continuationTail (a q : ℂ) (n : ℕ) : ℂ :=
  Entry_6_3_1_Coefficients.shiftedTail a q n

/-- One denominator-free product-tail summand. -/
noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) *
    q ^ RNotesQseries.triangular n * continuationTail a q n

noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a q n

/-- Pole-safe form of Part I, Entry 9.4.1. -/
def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q = clearingProduct a q * partialThetaSeries a q

/-! ## Absolute convergence -/

theorem continuedLeftTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (continuedLeftTerm a q) := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_6_3_1_Coefficients.exists_shiftedTail_norm_bound a q hq
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    (‖a‖ ^ 2) q (pow_nonneg (norm_nonneg a) 2) hq
  have hmajor : Summable (fun n : ℕ =>
      C * ((‖a‖ ^ 2) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n)) :=
    by simpa only [norm_pow] using hbase.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  simp only [continuedLeftTerm, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  rw [show ‖a‖ ^ (2 * n) = (‖a‖ ^ 2) ^ n by rw [pow_mul]]
  simp only [one_mul]
  calc
    (‖a‖ ^ 2) ^ n * ‖q‖ ^ RNotesQseries.triangular n *
        ‖continuationTail a q n‖ ≤
      (‖a‖ ^ 2) ^ n * ‖q‖ ^ RNotesQseries.triangular n * C := by
        gcongr
        exact hC n
    _ = C * ((‖a‖ ^ 2) ^ n *
        ‖q‖ ^ RNotesQseries.triangular n) := by ring

private theorem partialThetaFirst_summable
    (a q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ => a ^ (3 * n) * q ^ partialThetaExponent n) := by
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    (‖a‖ ^ 3) q (pow_nonneg (norm_nonneg a) 3) hq
  apply hbase.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, norm_pow,
    show ‖a‖ ^ (3 * n) = (‖a‖ ^ 3) ^ n by rw [pow_mul]]
  unfold partialThetaExponent
  rw [pow_add]
  simp only [norm_pow]
  have hpow : ‖q‖ ^ (n ^ 2) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right
      (pow_nonneg (norm_nonneg q) (RNotesQseries.triangular n)) hpow)
    (pow_nonneg (pow_nonneg (norm_nonneg a) 3) n)

private theorem partialThetaSecond_summable
    (a q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ =>
      a ^ (3 * n) * q ^ partialThetaExponent n *
        (a ^ 2 * q ^ (2 * n + 1))) := by
  have hfirst := partialThetaFirst_summable a q hq
  have hmajor : Summable (fun n : ℕ =>
      ‖a‖ ^ 2 * ‖q‖ *
        (‖a‖ ^ (3 * n) * ‖q‖ ^ partialThetaExponent n)) :=
    by simpa only [norm_mul, norm_pow] using
      hfirst.norm.mul_left (‖a‖ ^ 2 * ‖q‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  rw [norm_mul, norm_pow, norm_pow]
  have hpow : ‖q‖ ^ (2 * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [show ‖q‖ ^ (2 * n + 1) = ‖q‖ ^ (2 * n) * ‖q‖ by
    rw [pow_add, pow_one]]
  calc
    ‖a‖ ^ (3 * n) * ‖q‖ ^ partialThetaExponent n *
          (‖a‖ ^ 2 * (‖q‖ ^ (2 * n) * ‖q‖)) ≤
      ‖a‖ ^ (3 * n) * ‖q‖ ^ partialThetaExponent n *
          (‖a‖ ^ 2 * (1 * ‖q‖)) := by gcongr
    _ = ‖a‖ ^ 2 * ‖q‖ *
        (‖a‖ ^ (3 * n) * ‖q‖ ^ partialThetaExponent n) := by ring

theorem partialThetaTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (partialThetaTerm a q) := by
  have hfirst := partialThetaFirst_summable a q hq
  have hsecond := partialThetaSecond_summable a q hq
  apply (hfirst.sub hsecond).congr
  intro n
  unfold partialThetaTerm
  ring

/-! ## Matching q-difference equations -/

theorem continuationTail_split (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    continuationTail a q n =
      (1 + a * q ^ (n + 1)) * continuationTail a q (n + 1) := by
  exact Entry_6_3_1_Coefficients.shiftedTail_eq_factor_mul_succ a q hq n

/-- The Gosper certificate for the product-tail left series. -/
noncomputable def certificate (a q : ℂ) (n : ℕ) : ℂ :=
  (1 - a ^ 2 * q ^ (n + 1)) * continuedLeftTerm a q n

theorem continuedDifference_eq_certificate
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    continuedLeftTerm a q n -
        a ^ 3 * q ^ 2 * (1 + a * q) *
          continuedLeftTerm (a * q) q n =
      certificate a q n - certificate a q (n + 1) := by
  have htail := continuationTail_split a q hq n
  have hshift : continuationTail (a * q) q n =
      continuationTail a q (n + 1) := by
    unfold continuationTail Entry_6_3_1_Coefficients.shiftedTail
    apply congrArg (fun z : ℂ => qPochhammerInfinity z q)
    rw [pow_succ]
    ring
  unfold certificate
  simp only [continuedLeftTerm]
  rw [hshift]
  rw [htail, RNotesQseries.triangular_succ]
  simp only [pow_add, mul_pow]
  simp only [Nat.succ_eq_add_one]
  rw [pow_succ]
  ring

theorem certificate_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (certificate a q) := by
  have hterm := continuedLeftTerm_summable a q hq
  have hmajor : Summable (fun n : ℕ =>
      (1 + ‖a‖ ^ 2) * ‖continuedLeftTerm a q n‖) :=
    hterm.norm.mul_left (1 + ‖a‖ ^ 2)
  apply hmajor.of_norm_bounded
  intro n
  rw [certificate, norm_mul]
  have hqpow : ‖q ^ (n + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖1 - a ^ 2 * q ^ (n + 1)‖ * ‖continuedLeftTerm a q n‖ ≤
      (1 + ‖a‖ ^ 2 * ‖q ^ (n + 1)‖) *
        ‖continuedLeftTerm a q n‖ := by
          gcongr
          convert norm_sub_le (1 : ℂ) (a ^ 2 * q ^ (n + 1)) using 1 <;> (try rfl)
          simp [norm_pow]
    _ ≤ (1 + ‖a‖ ^ 2) * ‖continuedLeftTerm a q n‖ := by
      gcongr
      exact mul_le_of_le_one_right (sq_nonneg ‖a‖) hqpow

theorem tsum_certificate_difference (a q : ℂ) (hq : chapterDomain q) :
    (∑' n : ℕ, (certificate a q n - certificate a q (n + 1))) =
      certificate a q 0 := by
  have hcert := certificate_summable a q hq
  have hshift : Summable (fun n : ℕ => certificate a q (n + 1)) := by
    simpa [Function.comp_def] using
      hcert.comp_injective Nat.succ_injective
  calc
    (∑' n : ℕ, (certificate a q n - certificate a q (n + 1))) =
        (∑' n : ℕ, certificate a q n) -
          ∑' n : ℕ, certificate a q (n + 1) :=
      hcert.tsum_sub hshift
    _ = certificate a q 0 := by
      rw [hcert.tsum_eq_zero_add]
      ring

theorem continuedLeftSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    continuedLeftSeries a q =
      (1 - a ^ 2 * q) * clearingProduct a q +
        a ^ 3 * q ^ 2 * (1 + a * q) *
          continuedLeftSeries (a * q) q := by
  have ha := continuedLeftTerm_summable a q hq
  have haq := continuedLeftTerm_summable (a * q) q hq
  have hscaled := haq.mul_left (a ^ 3 * q ^ 2 * (1 + a * q))
  have hsum :
      continuedLeftSeries a q -
          a ^ 3 * q ^ 2 * (1 + a * q) *
            continuedLeftSeries (a * q) q = certificate a q 0 := by
    calc
      continuedLeftSeries a q -
            a ^ 3 * q ^ 2 * (1 + a * q) *
              continuedLeftSeries (a * q) q =
          (∑' n : ℕ, continuedLeftTerm a q n) -
            ∑' n : ℕ, a ^ 3 * q ^ 2 * (1 + a * q) *
              continuedLeftTerm (a * q) q n := by
        rw [continuedLeftSeries, continuedLeftSeries, tsum_mul_left]
      _ = ∑' n : ℕ, (continuedLeftTerm a q n -
            a ^ 3 * q ^ 2 * (1 + a * q) *
              continuedLeftTerm (a * q) q n) :=
        (ha.tsum_sub hscaled).symm
      _ = ∑' n : ℕ, (certificate a q n - certificate a q (n + 1)) :=
        tsum_congr (continuedDifference_eq_certificate a q hq)
      _ = certificate a q 0 := tsum_certificate_difference a q hq
  have hzero : certificate a q 0 =
      (1 - a ^ 2 * q) * clearingProduct a q := by
    unfold certificate continuedLeftTerm clearingProduct continuationTail
      Entry_6_3_1_Coefficients.shiftedTail
    simp
  rw [hzero] at hsum
  linear_combination hsum

theorem partialThetaTerm_zero (a q : ℂ) :
    partialThetaTerm a q 0 = 1 - a ^ 2 * q := by
  simp [partialThetaTerm, partialThetaExponent]

theorem partialThetaTerm_succ (a q : ℂ) (n : ℕ) :
    partialThetaTerm a q (n + 1) =
      a ^ 3 * q ^ 2 * partialThetaTerm (a * q) q n := by
  have hexp : partialThetaExponent (n + 1) =
      partialThetaExponent n + 3 * n + 2 := by
    unfold partialThetaExponent
    rw [RNotesQseries.triangular_succ]
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
    omega
  unfold partialThetaTerm
  rw [hexp]
  simp only [pow_add, mul_pow]
  ring

theorem partialThetaSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    partialThetaSeries a q =
      1 - a ^ 2 * q + a ^ 3 * q ^ 2 * partialThetaSeries (a * q) q := by
  have ha := partialThetaTerm_summable a q hq
  have htail :
      (∑' n : ℕ, partialThetaTerm a q (n + 1)) =
        a ^ 3 * q ^ 2 * partialThetaSeries (a * q) q := by
    rw [partialThetaSeries, ← tsum_mul_left]
    exact tsum_congr (partialThetaTerm_succ a q)
  rw [partialThetaSeries, ha.tsum_eq_zero_add, htail,
    partialThetaTerm_zero]

theorem clearingProduct_split (a q : ℂ) (hq : chapterDomain q) :
    clearingProduct a q =
      (1 + a * q) * clearingProduct (a * q) q := by
  simpa [clearingProduct, continuationTail,
    Entry_6_3_1_Coefficients.shiftedTail] using
      (Entry_6_3_1_Coefficients.shiftedTail_eq_factor_mul_succ a q hq 0)

theorem productPartialThetaSeries_functional
    (a q : ℂ) (hq : chapterDomain q) :
    clearingProduct a q * partialThetaSeries a q =
      (1 - a ^ 2 * q) * clearingProduct a q +
        a ^ 3 * q ^ 2 * (1 + a * q) *
          (clearingProduct (a * q) q * partialThetaSeries (a * q) q) := by
  rw [partialThetaSeries_functional a q hq,
    clearingProduct_split a q hq]
  ring

/-- One backward q-shift propagates the corrected identity. -/
theorem corrected_of_shift (a q : ℂ) (hq : chapterDomain q)
    (hshift : correctedStatement (a * q) q) : correctedStatement a q := by
  rw [correctedStatement] at hshift ⊢
  rw [continuedLeftSeries_functional a q hq,
    productPartialThetaSeries_functional a q hq, hshift]

/-! ## Local Rogers--Fine endpoint -/

theorem endpointLeftTerm_eq_literalLeftTerm
    (a q : ℂ) (n : ℕ) :
    Chapter01.RogersFineReciprocalEndpoint.leftTerm
        (a ^ 2 * q) (-a * q) q 0 n = literalLeftTerm a q n := by
  rw [Chapter01.RogersFineReciprocalEndpoint.leftTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero]
  unfold literalLeftTerm
  rw [show (a ^ 2 * q) ^ n = a ^ (2 * n) * q ^ n by
    rw [mul_pow, pow_mul]]
  have hqpow : q ^ n * q ^ Chapter01.Entry_1_6_1.backwardTriangular n =
      q ^ RNotesQseries.triangular n := by
    rw [← pow_add, Nat.add_comm,
      Chapter01.Entry_1_6_1.backwardTriangular_add]
  simp only [div_eq_mul_inv]
  rw [show (-1 : ℂ) ^ n * (a ^ (2 * n) * q ^ n) *
      q ^ Chapter01.Entry_1_6_1.backwardTriangular n =
      (-1 : ℂ) ^ n * a ^ (2 * n) *
        (q ^ n * q ^ Chapter01.Entry_1_6_1.backwardTriangular n) by ring,
    hqpow]

theorem affine_specialization (a q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_6_1.affinePochhammer
        (-a * q) ((a ^ 2 * q) * q) q n =
      (-a * q) ^ n * Upstream.finiteQPoch (-a * q) q n := by
  induction n with
  | zero => simp [Chapter01.Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Chapter01.Entry_1_6_1.affinePochhammer_succ, ih,
        Upstream.finiteQPoch_succ, pow_succ]
      ring

theorem endpointRightTerm_eq_partialThetaTerm
    (a q : ℂ) (hden : DenominatorAdmissible a q) (n : ℕ) :
    Chapter01.RogersFineReciprocalEndpoint.rightTerm
        (a ^ 2 * q) (-a * q) q 0 n = partialThetaTerm a q n := by
  rw [Chapter01.RogersFineReciprocalEndpoint.rightTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero,
    affine_specialization]
  simp only [zero_mul]
  rw [show Upstream.finiteQPoch 0 q n = 1 by
    simp [Upstream.finiteQPoch]]
  simp only [inv_one, mul_one]
  unfold partialThetaTerm partialThetaExponent
  rw [show (a ^ 2 * q) ^ n = a ^ (2 * n) * q ^ n by
    rw [mul_pow, pow_mul]]
  rw [show (-a * q) ^ n = (-1 : ℂ) ^ n * a ^ n * q ^ n by
    rw [mul_pow, neg_pow]]
  have hcancel := mul_inv_cancel₀ (hden n)
  have hq1 : q ^ n * q ^ Chapter01.Entry_1_6_1.backwardTriangular n =
      q ^ RNotesQseries.triangular n := by
    rw [← pow_add, Nat.add_comm,
      Chapter01.Entry_1_6_1.backwardTriangular_add]
  have hn : n + n * (n - 1) = n ^ 2 := by
    cases n with
    | zero => simp
    | succ n => simp; ring
  have hq2 : q ^ n * q ^ (n * (n - 1)) = q ^ (n ^ 2) := by
    rw [← pow_add, hn]
  have ha : a ^ (2 * n) * a ^ n = a ^ (3 * n) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : a ^ 2 * q * q ^ (2 * n) =
      a ^ 2 * q ^ (2 * n + 1) := by
    rw [pow_succ']
    ring
  calc
    (-1 : ℂ) ^ n * (a ^ (2 * n) * q ^ n) *
            q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          ((-1 : ℂ) ^ n * a ^ n * q ^ n *
            Upstream.finiteQPoch (-a * q) q n) *
        q ^ (n * (n - 1)) * (1 - a ^ 2 * q * q ^ (2 * n)) *
          (Upstream.finiteQPoch (-a * q) q n)⁻¹ =
      (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
        (a ^ (2 * n) * a ^ n) *
        ((q ^ n * q ^ Chapter01.Entry_1_6_1.backwardTriangular n) *
          (q ^ n * q ^ (n * (n - 1)))) *
        (1 - a ^ 2 * q * q ^ (2 * n)) *
        (Upstream.finiteQPoch (-a * q) q n *
          (Upstream.finiteQPoch (-a * q) q n)⁻¹)) := by ring
    _ = a ^ (3 * n) *
        (q ^ RNotesQseries.triangular n * q ^ (n ^ 2)) *
        (1 - a ^ 2 * q ^ (2 * n + 1)) := by
      rw [← mul_pow, hq1, hq2, ha, hfactor, hcancel]
      simp
    _ = a ^ (3 * n) *
        q ^ (RNotesQseries.triangular n + n ^ 2) *
        (1 - a ^ 2 * q ^ (2 * n + 1)) := by
      rw [show q ^ (RNotesQseries.triangular n + n ^ 2) =
        q ^ RNotesQseries.triangular n * q ^ (n ^ 2) by
          rw [pow_add]]

theorem localLiteralIdentity (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hlocal : ‖a ^ 2 * q‖ < 1) :
    literalLeftSeries a q = partialThetaSeries a q := by
  have haq : ‖a * q‖ < 1 := by
    have hsq : ‖a * q‖ ^ 2 < 1 := by
      rw [← norm_pow]
      calc
        ‖(a * q) ^ 2‖ = ‖a ^ 2 * q‖ * ‖q‖ := by
          rw [show (a * q) ^ 2 = (a ^ 2 * q) * q by ring, norm_mul]
        _ < 1 * 1 := mul_lt_mul_of_nonneg hlocal hq
          (norm_nonneg (a ^ 2 * q)) (norm_nonneg q)
        _ = 1 := by ring
    have habs := (sq_lt_one_iff_abs_lt_one ‖a * q‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg (a * q))] using habs
  have hden : DenominatorAdmissible a q := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-a * q) q (by simpa using haq) hq n
  have hend := Chapter01.RogersFineReciprocalEndpoint.endpointIdentity
    (a ^ 2 * q) (-a * q) q hq hq0 hlocal hden
  rw [Chapter01.RogersFineReciprocalEndpoint.leftSeries,
    Chapter01.RogersFineReciprocalEndpoint.rightSeries] at hend
  calc
    literalLeftSeries a q =
        ∑' n : ℕ,
          Chapter01.RogersFineReciprocalEndpoint.leftTerm
            (a ^ 2 * q) (-a * q) q 0 n := by
      rw [literalLeftSeries]
      exact tsum_congr fun n => (endpointLeftTerm_eq_literalLeftTerm a q n).symm
    _ = ∑' n : ℕ,
          Chapter01.RogersFineReciprocalEndpoint.rightTerm
            (a ^ 2 * q) (-a * q) q 0 n := hend
    _ = partialThetaSeries a q := by
      rw [partialThetaSeries]
      exact tsum_congr (endpointRightTerm_eq_partialThetaTerm a q hden)

theorem clearingProduct_mul_literalLeftSeries
    (a q : ℂ) (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    clearingProduct a q * literalLeftSeries a q = continuedLeftSeries a q := by
  rw [literalLeftSeries, continuedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq n
  rw [clearingProduct, hsplit]
  unfold literalLeftTerm continuedLeftTerm continuationTail
    Entry_6_3_1_Coefficients.shiftedTail
  have harg : (-a * q) * q ^ n = -(a * q ^ (n + 1)) := by
    rw [pow_succ]
    ring
  rw [harg]
  simp only [div_eq_mul_inv]
  have hcancel := mul_inv_cancel₀ (hden n)
  calc
    Upstream.finiteQPoch (-a * q) q n *
          qPochhammerInfinity (-(a * q ^ (n + 1))) q *
          ((-1 : ℂ) ^ n * a ^ (2 * n) *
            q ^ RNotesQseries.triangular n *
              (Upstream.finiteQPoch (-a * q) q n)⁻¹) =
        (Upstream.finiteQPoch (-a * q) q n *
          (Upstream.finiteQPoch (-a * q) q n)⁻¹) *
          ((-1 : ℂ) ^ n * a ^ (2 * n) *
            q ^ RNotesQseries.triangular n *
              qPochhammerInfinity (-(a * q ^ (n + 1))) q) := by ring
    _ = _ := by rw [hcancel, one_mul]

theorem localCorrectedIdentity (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hlocal : ‖a ^ 2 * q‖ < 1) : correctedStatement a q := by
  have haq : ‖a * q‖ < 1 := by
    have hsq : ‖a * q‖ ^ 2 < 1 := by
      rw [← norm_pow]
      calc
        ‖(a * q) ^ 2‖ = ‖a ^ 2 * q‖ * ‖q‖ := by
          rw [show (a * q) ^ 2 = (a ^ 2 * q) * q by ring, norm_mul]
        _ < 1 * 1 := mul_lt_mul_of_nonneg hlocal hq
          (norm_nonneg (a ^ 2 * q)) (norm_nonneg q)
        _ = 1 := by ring
    have habs := (sq_lt_one_iff_abs_lt_one ‖a * q‖).mp hsq
    simpa [abs_of_nonneg (norm_nonneg (a * q))] using habs
  have hden : DenominatorAdmissible a q := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-a * q) q (by simpa using haq) hq n
  rw [correctedStatement, ← clearingProduct_mul_literalLeftSeries a q hq hden,
    localLiteralIdentity a q hq hq0 hlocal]

/-! ## Global propagation and the zero-base endpoint -/

theorem exists_local_shift (a q : ℂ) (hq : chapterDomain q) :
    ∃ N : ℕ, ‖(a * q ^ N) ^ 2 * q‖ < 1 := by
  have ht : Tendsto (fun N : ℕ => (a * q ^ N) ^ 2 * q) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    simpa using ((tendsto_const_nhds.mul hpow).pow 2).mul_const q
  have hnorm := tendsto_norm.comp ht
  have hzero : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hevent : ∀ᶠ N : ℕ in atTop, ‖(a * q ^ N) ^ 2 * q‖ < 1 :=
    hnorm.eventually (eventually_lt_nhds hzero)
  exact Filter.Eventually.exists hevent

theorem corrected_of_iterate (a q : ℂ) (hq : chapterDomain q) (N : ℕ)
    (hN : correctedStatement (a * q ^ N) q) : correctedStatement a q := by
  induction N generalizing a with
  | zero => simpa using hN
  | succ N ih =>
      have hshift : correctedStatement (a * q) q := by
        apply ih (a := a * q)
        simpa [pow_succ, mul_assoc, mul_comm q] using hN
      exact corrected_of_shift a q hq hshift

theorem correctedIdentity_q_zero (a : ℂ) : correctedStatement a 0 := by
  rw [correctedStatement]
  have hleft : continuedLeftSeries a 0 = 1 := by
    rw [continuedLeftSeries, tsum_eq_single 0]
    · simp [continuedLeftTerm, continuationTail,
        Entry_6_3_1_Coefficients.shiftedTail]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [continuedLeftTerm, RNotesQseries.triangular_succ]
      simp
  have hright : partialThetaSeries a 0 = 1 := by
    rw [partialThetaSeries, tsum_eq_single 0]
    · simp [partialThetaTerm, partialThetaExponent]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [partialThetaTerm_succ]
      simp
  rw [hleft, hright]
  simp [clearingProduct,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

/-- Product-tail Entry 9.4.1 on the full chapter disk. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedIdentity_q_zero a
  · obtain ⟨N, hlocal⟩ := exists_local_shift a q hq
    apply corrected_of_iterate a q hq N
    exact localCorrectedIdentity (a * q ^ N) q hq hq0 hlocal

/-- On the ordinary regular locus the continuation recovers Entry 9.4.1. -/
theorem regularLocusIdentity (a q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible a q) :
    literalLeftSeries a q = partialThetaSeries a q := by
  have hprod := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q) q hq hden
  apply mul_left_cancel₀ hprod
  change clearingProduct a q * literalLeftSeries a q =
    clearingProduct a q * partialThetaSeries a q
  rw [clearingProduct_mul_literalLeftSeries a q hq hden]
  exact correctedIdentity a q hq

end

end RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary


