-- Prove2me | Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
-- name    : RNotes_PartII_Chapter02_Entry_2_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:14:28.927533+00:00
-- url     : https://prove2.me/theorems/2cdda92f-0e01-5484-8561-1b9ab4fdd717
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_3_4
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 48 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_3_4 of the rnote repository at 10f18208.

import Definitions.hex_59.hex_87.Def_RNotes_PartII_Chapter02_Entry_2_3_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.3.4

Entry 2.3.4, notebook page 35, states that for `|q|<1`,

    sum n>=0 (-q^2;q^4)_n q^(n^2+n)
      / ((q^2;q^2)_n (q^2;q^4)_n (1-q^(2n+1)))
      = (f(-q^6,-q^10) + q f(-q^2,-q^14)) / phi(-q^2).

The printed proof first replaces `q` by `-q`.  At that sign it specializes
limiting Sears--Thomae with base `q^2` and parameters
`A=iq`, `B=-iq`, `D=q`, and `E=-q^3`.  The transformed series is the even
part of a q-binomial series.  We replace the source's symbols `i^(1/2)` and
`i^(3/2)` by an algebraic choice `w^2=i`, so no fractional power occurs.

The last step is deliberately elementary.  Jacobi's product converts the
two q-binomial product terms to `f(w,w⁻¹q)` and `f(-w,-w⁻¹q)`.  Splitting
their bilateral sums first by parity and then by parity once more gives the
four residue classes modulo four.  Those four classes are exactly the two
theta series printed in the entry.  Thus the formal proof preserves the
source's finite residue-class calculation instead of hiding it behind a
modular-form identity.
-/

namespace RNotes.PartII.Chapter02.Entry_2_3_4

open RNotes
open SearsThomae
open LimitingSearsThomae
open Filter
open scoped Topology

/-- The surrounding Chapter 2 analytic convention. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The summand printed in Entry 2.3.4. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n *
      q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
      (1 - q ^ (2 * n + 1)))

/-- The source series. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The numerator printed on the right of Entry 2.3.4. -/
noncomputable def rightNumerator (q : ℂ) : ℂ :=
  ramanujanTheta (-q ^ 6) (-q ^ 10) +
    q * ramanujanTheta (-q ^ 2) (-q ^ 14)

/-- Entry 2.3.4 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = rightNumerator q / Chapter01.Entry_1_4_9.phiNeg (q ^ 2)

/-- The chapter disk makes all finite factors printed in the denominator,
and the final theta denominator, nonzero. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0) ∧
      (∀ n : ℕ, RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n ≠ 0) ∧
      (∀ n : ℕ, 1 - q ^ (2 * n + 1) ≠ 0) ∧
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact Chapter01.Heine.norm_sq_lt_one (q ^ 2) hq2
  refine ⟨finiteEulerPochhammer_ne_zero (q ^ 2) hq2, ?_, ?_,
    Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2⟩
  · intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) (q ^ 4) hq2 hq4 n
  · intro n hzero
    have hp : q ^ (2 * n + 1) = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm : ‖q‖ ^ (2 * n + 1) = 1 := by
      rw [← norm_pow, hp]
      norm_num
    have hlt : ‖q‖ ^ (2 * n + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith

/-! ## The source's preliminary substitution `q -> -q` -/

/-- The summand after the source replaces the printed variable by its
negative.  Its last denominator is consequently `1+q^(2n+1)`. -/
noncomputable def signedLeftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n *
      q ^ (n ^ 2 + n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
      (1 + q ^ (2 * n + 1)))

noncomputable def signedLeftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, signedLeftTerm q n

/-- The theta numerator obtained after the same sign substitution. -/
noncomputable def signedRightNumerator (q : ℂ) : ℂ :=
  ramanujanTheta (-q ^ 6) (-q ^ 10) -
    q * ramanujanTheta (-q ^ 2) (-q ^ 14)

/-! ## The limiting Sears specialization -/

/-- Pairing the two conjugate-looking upper parameters gives the numerator
`(-q^2;q^4)_n`.  This is a formal sign pairing, not complex conjugation. -/
theorem finite_upper_pair (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (Complex.I * q) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-(Complex.I * q)) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n := by
  have h := Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (Complex.I * q) (q ^ 2) n
  convert h using 1 <;> (try rfl) <;> simp [mul_pow] <;> ring

/-- The two lower Sears factors, together with the omitted initial factor
`1+q`, are precisely the odd denominator printed after `q -> -q`. -/
theorem finite_lower_pair_scaled (q : ℂ) (n : ℕ) :
    (1 + q) * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
        (1 + q ^ (2 * n + 1)) := by
  have hpair := Chapter01.Entry_1_4_6.finitePoch_mul_neg q (q ^ 2) n
  have hsucc := RNotes.Upstream.finiteQPoch_succ (-q) (q ^ 2) n
  have hshift := Entry_2_2_1.finitePochhammer_succ_eq_initial_mul_shift
    (-q) (q ^ 2) n
  have hpow : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by
    calc
      q * (q ^ 2) ^ n = q ^ 1 * q ^ (2 * n) := by
        rw [pow_one, pow_mul]
      _ = q ^ (1 + 2 * n) := by rw [pow_add]
      _ = q ^ (2 * n + 1) := by congr 1 <;> omega
  have hpair' :
      RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n := by
    convert hpair using 1 <;> (try rfl) <;> ring
  have hshift' :
      RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) =
        (1 + q) * RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n := by
    convert hshift using 1 <;> (try rfl) <;> ring
  have hfactor : 1 - -q * (q ^ 2) ^ n = 1 + q ^ (2 * n + 1) := by
    rw [← hpow]
    ring
  calc
    (1 + q) * RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n =
        RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) := by
      rw [hshift']
      ring
    _ = (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n) *
        (1 + q ^ (2 * n + 1)) := by
      rw [hsucc, hfactor]
      ring
    _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
        (1 + q ^ (2 * n + 1)) := by
      rw [hpair']

/-- One specialized Sears term is `(1+q)` times the signed source term. -/
theorem limitingLeftTerm_eq_scaled_signedLeftTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    limitingLeftTerm (Complex.I * q) (-(Complex.I * q))
        q (-q ^ 3) (q ^ 2) n =
      (1 + q) * signedLeftTerm q n := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hqden := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 n
  have hq3norm : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3den := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q ^ 3) (q ^ 2) hq3norm hq2 n
  have hu := finite_upper_pair q n
  have hl := finite_lower_pair_scaled q n
  have hratio :
      q * (-q ^ 3) / ((Complex.I * q) * (-(Complex.I * q))) = -q ^ 2 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · field_simp [hq0]
      simp
  have hpower :
      (-1 : ℂ) ^ n * (-q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2 =
        q ^ (n ^ 2 + n) := by
    rw [show (-q ^ 2) ^ n = (-1 : ℂ) ^ n * (q ^ 2) ^ n by
      rw [show -q ^ 2 = (-1 : ℂ) * q ^ 2 by ring, mul_pow]]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [show n ^ 2 + n = 2 * n + 2 * Nat.choose n 2 by
      calc
        n ^ 2 + n = n * (n + 1) := by ring
        _ = 2 * RNotesQseries.triangular n := by
          rw [RNotesQseries.two_mul_triangular]
        _ = 2 * n + 2 * Nat.choose n 2 := by
          rw [RNotesQseries.triangular,
            RNotes.forward_triangular_eq_choose_add]
          omega,
      pow_add, pow_mul, pow_mul]
    calc
      (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (q ^ 2) ^ n) *
            (q ^ 2) ^ Nat.choose n 2 =
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            ((q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2) := by ring
      _ = (q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2 := by rw [hsign]; ring
  unfold limitingLeftTerm signedLeftTerm
  rw [hratio]
  calc
    (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (Complex.I * q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-(Complex.I * q)) (q ^ 2) n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n) *
        (-q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2 =
      RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n *
        q ^ (n ^ 2 + n) /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)) := by
      calc
        (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (Complex.I * q) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (-(Complex.I * q)) (q ^ 2) n /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch q (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n) *
            (-q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2 =
          (RNotes.Upstream.finiteQPoch (Complex.I * q) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (-(Complex.I * q)) (q ^ 2) n) *
            ((-1 : ℂ) ^ n * (-q ^ 2) ^ n *
              (q ^ 2) ^ Nat.choose n 2) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)) := by ring
        _ = RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n *
            q ^ (n ^ 2 + n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)) := by
          rw [hu, hpower]
    _ = (1 + q) *
        (RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 4) n *
          q ^ (n ^ 2 + n) /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
            (1 + q ^ (2 * n + 1)))) := by
      have hpair0 :
          RNotes.Upstream.finiteQPoch q (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n ≠ 0 :=
        mul_ne_zero hqden hq3den
      have h1q : 1 + q ≠ 0 := by
        intro heq
        have hqm : q = -1 := by linear_combination heq
        rw [hqm] at hq
        norm_num [chapterDomain] at hq
      have hdenEq :
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
              (1 + q ^ (2 * n + 1)) =
            (1 + q) *
              (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n) := by
        rw [← hl]
        ring
      rw [show RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
          (1 + q ^ (2 * n + 1)) =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          ((1 + q) *
            (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)) by
        calc
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
                (1 + q ^ (2 * n + 1)) =
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
                (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
                  (1 + q ^ (2 * n + 1))) := by ring
          _ = RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              ((1 + q) *
                (RNotes.Upstream.finiteQPoch q (q ^ 2) n *
                  RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)) := by
            rw [hdenEq]]
      field_simp [hEuler, hqden, hq3den, h1q]

/-- Summing the preceding term identity preserves the removable factor
`1+q`; it will cancel against the shifted infinite product on the Sears side. -/
theorem limitingLeft_eq_scaled_signedLeftSeries
    (q : ℂ) (hq : chapterDomain q) :
    limitingLeft (Complex.I * q) (-(Complex.I * q))
        q (-q ^ 3) (q ^ 2) =
      (1 + q) * signedLeftSeries q := by
  rw [limitingLeft, signedLeftSeries, ← tsum_mul_left]
  exact tsum_congr fun n => limitingLeftTerm_eq_scaled_signedLeftTerm q hq n

/-! ## Even q-binomial projection of the transformed series -/

/-- The even part of the q-binomial series with upper parameter `i`. -/
noncomputable def evenBinomialSeries (q z : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialTerm Complex.I q z (2 * n)

/-- Joining the even and odd finite factors changes the transformed
Sears coefficient from base `q^2` to base `q`. -/
theorem finite_transformed_products (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch Complex.I q (2 * n) =
        RNotes.Upstream.finiteQPoch Complex.I (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (Complex.I * q) (q ^ 2) n ∧
      RNotes.Upstream.finiteQPoch q q (2 * n) =
        RNotes.Upstream.finiteQPoch q (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  constructor
  · simpa [mul_comm] using
      Chapter01.Entry_1_4_6.finitePoch_even_odd Complex.I q n
  · convert Chapter01.Entry_1_4_6.finitePoch_even_odd q q n using 1 <;> (try rfl) <;> ring

/-- With `z^2=iq^2`, one transformed Sears term is the `2n`th
q-binomial term. -/
theorem limitingRightTerm_eq_evenBinomialTerm
    (q z : ℂ) (hz : z ^ 2 = Complex.I * q ^ 2)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    limitingRightTerm (Complex.I * q) (-(Complex.I * q))
        q (-q ^ 3) (q ^ 2) n =
      qBinomialTerm Complex.I q z (2 * n) := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  have hEulerQ := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero q hq (2 * n)
  have hqden := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 n
  have hp := finite_transformed_products q n
  have hDB : q / (-(Complex.I * q)) = Complex.I := by
    field_simp [hq0]
    simp
  have hEA : (-q ^ 3) / (Complex.I * q) = Complex.I * q ^ 2 := by
    field_simp [hq0]
    simp
  have hzpow : z ^ (2 * n) = (Complex.I * q ^ 2) ^ n := by
    rw [pow_mul, hz]
  unfold limitingRightTerm qBinomialTerm qBinomialCoefficient
  rw [hDB, hEA, hp.1, hp.2, hzpow]
  field_simp [hEulerQ, hEuler, hqden]

/-- Hence the complete transformed series is the even q-binomial part. -/
theorem limitingRight_eq_evenBinomialSeries
    (q z : ℂ) (hz : z ^ 2 = Complex.I * q ^ 2)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    limitingRight (Complex.I * q) (-(Complex.I * q))
        q (-q ^ 3) (q ^ 2) = evenBinomialSeries q z := by
  rw [limitingRight, evenBinomialSeries]
  exact tsum_congr fun n =>
    limitingRightTerm_eq_evenBinomialTerm q z hz hq hq0 n

/-- Adding a q-binomial series at opposite arguments projects onto its
even coefficients.  The upper parameter plays no role in the parity step. -/
theorem qBinomial_even_projection (q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qBinomialSeries Complex.I q z + qBinomialSeries Complex.I q (-z) =
      2 * evenBinomialSeries q z := by
  have hs := qBinomialSeries_summable Complex.I q z hq hz
  have hsn := qBinomialSeries_summable Complex.I q (-z) hq (by simpa using hz)
  have hse : Summable (fun n : ℕ => qBinomialTerm Complex.I q z (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hso : Summable (fun n : ℕ =>
      qBinomialTerm Complex.I q z (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsne : Summable (fun n : ℕ =>
      qBinomialTerm Complex.I q (-z) (2 * n)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsno : Summable (fun n : ℕ =>
      qBinomialTerm Complex.I q (-z) (2 * n + 1)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd
    (f := qBinomialTerm Complex.I q z) hse hso
  have hsplitNeg := tsum_even_add_odd
    (f := qBinomialTerm Complex.I q (-z)) hsne hsno
  rw [qBinomialSeries, qBinomialSeries, ← hsplit, ← hsplitNeg]
  have heven :
      (∑' n : ℕ, qBinomialTerm Complex.I q (-z) (2 * n)) =
        ∑' n : ℕ, qBinomialTerm Complex.I q z (2 * n) := by
    apply tsum_congr
    intro n
    unfold qBinomialTerm
    rw [(by simp : Even (2 * n)).neg_pow]
  have hodd :
      (∑' n : ℕ, qBinomialTerm Complex.I q (-z) (2 * n + 1)) =
        -(∑' n : ℕ, qBinomialTerm Complex.I q z (2 * n + 1)) := by
    calc
      (∑' n : ℕ, qBinomialTerm Complex.I q (-z) (2 * n + 1)) =
          ∑' n : ℕ, -qBinomialTerm Complex.I q z (2 * n + 1) := by
        apply tsum_congr
        intro n
        unfold qBinomialTerm
        rw [(by simp : Odd (2 * n + 1)).neg_pow]
        ring
      _ = -(∑' n : ℕ, qBinomialTerm Complex.I q z (2 * n + 1)) := by
        rw [tsum_neg]
  rw [heven, hodd, evenBinomialSeries]
  ring

/-- The q-binomial theorem evaluates the even projection.  The asymmetric
cross-products are the form in which Jacobi's product applies after one
initial factor is restored. -/
theorem evenBinomial_product_cross (q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    2 * qPochhammerInfinity z q * qPochhammerInfinity (-z) q *
        evenBinomialSeries q z =
      qPochhammerInfinity (Complex.I * z) q *
          qPochhammerInfinity (-z) q +
        qPochhammerInfinity (-(Complex.I * z)) q *
          qPochhammerInfinity z q := by
  have hprojection := qBinomial_even_projection q z hq hz
  have hplus := qBinomialTheorem Complex.I q z hq hz
  have hminus := qBinomialTheorem Complex.I q (-z) hq (by simpa using hz)
  have hz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one z q hz hq
  have hnegz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-z) q (by simpa using hz) hq
  rw [hplus, hminus] at hprojection
  calc
    2 * qPochhammerInfinity z q * qPochhammerInfinity (-z) q *
          evenBinomialSeries q z =
        qPochhammerInfinity z q * qPochhammerInfinity (-z) q *
          (2 * evenBinomialSeries q z) := by ring
    _ = qPochhammerInfinity z q * qPochhammerInfinity (-z) q *
          (qPochhammerInfinity (Complex.I * z) q /
              qPochhammerInfinity z q +
            qPochhammerInfinity (Complex.I * -z) q /
              qPochhammerInfinity (-z) q) := by rw [← hprojection]
    _ = qPochhammerInfinity (Complex.I * z) q *
          qPochhammerInfinity (-z) q +
        qPochhammerInfinity (-(Complex.I * z)) q *
          qPochhammerInfinity z q := by
      field_simp [hz0, hnegz0]

/-! ## Sears bridge -/

/-- The infinite sign-pair removes the algebraic square root from the
q-binomial common denominator. -/
theorem infinite_argument_pair (q z : ℂ)
    (hz : z ^ 2 = Complex.I * q ^ 2) (hq : chapterDomain q) :
    qPochhammerInfinity z q * qPochhammerInfinity (-z) q =
      qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) := by
  have h := qPochhammerInfinity_mul_neg z q hq
  convert h using 1 <;> (try rfl)
  rw [hz]

/-- Limiting Sears--Thomae at the exact parameters used in the source. -/
theorem searsBridge
    (q z : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hz : z ^ 2 = Complex.I * q ^ 2) :
    qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
      qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
        evenBinomialSeries q z := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hA0 : Complex.I * q ≠ 0 := mul_ne_zero (by simp) hq0
  have hB0 : -(Complex.I * q) ≠ 0 := neg_ne_zero.mpr hA0
  have hE0 : -q ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hq0)
  have hD : DenominatorAdmissible q (q ^ 2) := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 n
  have hq3norm : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hE : DenominatorAdmissible (-q ^ 3) (q ^ 2) := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q ^ 3) (q ^ 2) hq3norm hq2 n
  have hEA : (-q ^ 3) / (Complex.I * q) = Complex.I * q ^ 2 := by
    field_simp [hq0]
    simp
  have hEAnorm : ‖(-q ^ 3) / (Complex.I * q)‖ < 1 := by
    rw [hEA, norm_mul, Complex.norm_I, one_mul]
    exact hq2
  have hcross := limitingSearsThomae_crossMultiplied
    (Complex.I * q) (-(Complex.I * q)) q (-q ^ 3) (q ^ 2)
    hq2 hq20 hA0 hB0 hq0 hE0 (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hEAnorm hD hE
  rw [hEA, limitingLeft_eq_scaled_signedLeftSeries q hq,
    limitingRight_eq_evenBinomialSeries q z hz hq hq0] at hcross
  have hshift := qPochhammerInfinity_eq_finite_mul_shift
    (-q) (q ^ 2) hq2 1
  have hshift' :
      qPochhammerInfinity (-q) (q ^ 2) =
        (1 + q) * qPochhammerInfinity (-q ^ 3) (q ^ 2) := by
    calc
      qPochhammerInfinity (-q) (q ^ 2) =
          RNotes.Upstream.finiteQPoch (-q) (q ^ 2) 1 *
            qPochhammerInfinity (-q * (q ^ 2) ^ 1) (q ^ 2) := hshift
      _ = (1 + q) * qPochhammerInfinity (-q ^ 3) (q ^ 2) := by
        have hf : RNotes.Upstream.finiteQPoch (-q) (q ^ 2) 1 = 1 + q := by
          simp
        rw [hf]
        congr 1
        ring
  calc
    qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
        qPochhammerInfinity (-q ^ 3) (q ^ 2) *
          ((1 + q) * signedLeftSeries q) := by rw [hshift']; ring
    _ = qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
          evenBinomialSeries q z := hcross

/-- Sears plus the even q-binomial projection leaves two explicit product
terms, with every algebraic-root product already cancelled. -/
theorem twice_product_mul_signedLeftSeries
    (q z : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hz : z ^ 2 = Complex.I * q ^ 2) :
    2 * qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
      qPochhammerInfinity (Complex.I * z) q *
          qPochhammerInfinity (-z) q +
        qPochhammerInfinity (-(Complex.I * z)) q *
          qPochhammerInfinity z q := by
  have hznorm : ‖z‖ < 1 := by
    have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
    have hbase : Entry_2_3_2.chapterDomain (Complex.I * q ^ 2) := by
      simpa [Entry_2_3_2.chapterDomain, norm_mul, Complex.norm_I] using hq2
    exact Entry_2_3_2.root_norm_lt_one (Complex.I * q ^ 2) z
      hbase hz
  have hbinomial := evenBinomial_product_cross q z hq hznorm
  have hpair := infinite_argument_pair q z hz hq
  have hsears := searsBridge q z hq hq0 hz
  calc
    2 * qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
        2 * (qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
          evenBinomialSeries q z) := by
      rw [show 2 * qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
          2 * (qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q) by ring,
        hsears]
    _ = 2 * qPochhammerInfinity z q * qPochhammerInfinity (-z) q *
          evenBinomialSeries q z := by rw [← hpair]; ring
    _ = qPochhammerInfinity (Complex.I * z) q *
          qPochhammerInfinity (-z) q +
        qPochhammerInfinity (-(Complex.I * z)) q *
          qPochhammerInfinity z q := hbinomial

/-! ## A reusable elementary theta dissection -/

theorem even_c_exponent (n : ℕ) :
    Nat.choose (2 * n) 2 = n + 4 * Nat.choose n 2 := by
  have hbig := Chapter01.Entry_1_7_6.two_choose_add_eq_sq (2 * n)
  have hsmall := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

theorem even_a_exponent (n : ℕ) :
    2 * n + 2 * Nat.choose (2 * n) 2 =
      4 * n + 8 * Nat.choose n 2 := by
  rw [even_c_exponent]
  omega

theorem odd_c_exponent (n : ℕ) :
    Nat.choose (2 * n + 1) 2 = 3 * n + 4 * Nat.choose n 2 := by
  have hbig := Chapter01.Entry_1_7_6.two_choose_add_eq_sq (2 * n + 1)
  have hsmall := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

theorem odd_a_exponent (n : ℕ) :
    2 * n + 1 + 2 * Nat.choose (2 * n + 1) 2 =
      1 + 8 * n + 8 * Nat.choose n 2 := by
  rw [odd_c_exponent]
  omega

/-- Even indices in `f(a,ac)` form another Ramanujan theta series.  This is
the algebraic core of a two-dissection and is valid without analytic
hypotheses. -/
theorem thetaTerm_even_mul (a c : ℂ) (n : ℤ) :
    ramanujanThetaTerm a (a * c) (2 * n) =
      ramanujanThetaTerm (a ^ 4 * c) (a ^ 4 * c ^ 3) n := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm a (a * c) ((2 * n : ℕ) : ℤ) =
        ramanujanThetaTerm (a ^ 4 * c) (a ^ 4 * c ^ 3) (n : ℤ)
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show a * (a * c) = a ^ 2 * c by ring,
        show (a ^ 4 * c) * (a ^ 4 * c ^ 3) = a ^ 8 * c ^ 4 by ring,
        mul_pow, mul_pow, mul_pow,
        ← pow_mul a 2 (Nat.choose (2 * n) 2),
        ← pow_mul a 4 n, ← pow_mul a 8 (Nat.choose n 2),
        ← pow_mul c 4 (Nat.choose n 2)]
      calc
        a ^ (2 * n) * (a ^ (2 * Nat.choose (2 * n) 2) *
            c ^ Nat.choose (2 * n) 2) =
          a ^ (2 * n + 2 * Nat.choose (2 * n) 2) *
            c ^ Nat.choose (2 * n) 2 := by rw [pow_add]; ring
        _ = a ^ (4 * n + 8 * Nat.choose n 2) *
            c ^ (n + 4 * Nat.choose n 2) := by
          rw [even_a_exponent, even_c_exponent]
        _ = (a ^ (4 * n) * c ^ n) *
            (a ^ (8 * Nat.choose n 2) *
              c ^ (4 * Nat.choose n 2)) := by
          rw [pow_add, pow_add]
          ring
  | negSucc n =>
      change ramanujanThetaTerm a (a * c)
          (-((2 * (n + 1) : ℕ) : ℤ)) =
        ramanujanThetaTerm (a ^ 4 * c) (a ^ 4 * c ^ 3)
          (-((n + 1 : ℕ) : ℤ))
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show a * (a * c) = a ^ 2 * c by ring,
        show (a ^ 4 * c) * (a ^ 4 * c ^ 3) = a ^ 8 * c ^ 4 by ring,
        mul_pow, mul_pow, mul_pow, mul_pow,
        ← pow_mul a 4 (n + 1), ← pow_mul c 3 (n + 1),
        ← pow_mul a 2 (Nat.choose (2 * (n + 1)) 2),
        ← pow_mul a 8 (Nat.choose (n + 1) 2),
        ← pow_mul c 4 (Nat.choose (n + 1) 2)]
      calc
        (a ^ (2 * (n + 1)) * c ^ (2 * (n + 1))) *
            (a ^ (2 * Nat.choose (2 * (n + 1)) 2) *
              c ^ Nat.choose (2 * (n + 1)) 2) =
          a ^ (2 * (n + 1) + 2 * Nat.choose (2 * (n + 1)) 2) *
            c ^ (2 * (n + 1) + Nat.choose (2 * (n + 1)) 2) := by
          rw [pow_add, pow_add]
          ring
        _ = a ^ (4 * (n + 1) + 8 * Nat.choose (n + 1) 2) *
            c ^ (3 * (n + 1) + 4 * Nat.choose (n + 1) 2) := by
          rw [even_a_exponent, even_c_exponent]
          congr 2 <;> omega
        _ = (a ^ (4 * (n + 1)) * c ^ (3 * (n + 1))) *
            (a ^ (8 * Nat.choose (n + 1) 2) *
              c ^ (4 * Nat.choose (n + 1) 2)) := by
          rw [pow_add, pow_add]
          ring

/-- Odd indices in `f(a,ac)` form `a` times a second theta series.  Writing
the second parameter as `ac` avoids division and makes the identity valid at
`a=0` as well. -/
theorem thetaTerm_odd_mul (a c : ℂ) (n : ℤ) :
    ramanujanThetaTerm a (a * c) (2 * n + 1) =
      a * ramanujanThetaTerm (a ^ 8 * c ^ 3) c n := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm a (a * c) ((2 * n + 1 : ℕ) : ℤ) =
        a * ramanujanThetaTerm (a ^ 8 * c ^ 3) c (n : ℤ)
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show a * (a * c) = a ^ 2 * c by ring,
        show (a ^ 8 * c ^ 3) * c = a ^ 8 * c ^ 4 by ring,
        mul_pow, mul_pow, mul_pow,
        ← pow_mul a 2 (Nat.choose (2 * n + 1) 2),
        ← pow_mul a 8 n, ← pow_mul c 3 n,
        ← pow_mul a 8 (Nat.choose n 2),
        ← pow_mul c 4 (Nat.choose n 2)]
      calc
        a ^ (2 * n + 1) *
            (a ^ (2 * Nat.choose (2 * n + 1) 2) *
              c ^ Nat.choose (2 * n + 1) 2) =
          a ^ (2 * n + 1 + 2 * Nat.choose (2 * n + 1) 2) *
            c ^ Nat.choose (2 * n + 1) 2 := by rw [pow_add]; ring
        _ = a ^ (1 + 8 * n + 8 * Nat.choose n 2) *
            c ^ (3 * n + 4 * Nat.choose n 2) := by
          rw [odd_a_exponent, odd_c_exponent]
        _ = a * ((a ^ (8 * n) * c ^ (3 * n)) *
            (a ^ (8 * Nat.choose n 2) *
              c ^ (4 * Nat.choose n 2))) := by
          rw [pow_add, pow_add, pow_add]
          ring
  | negSucc n =>
      change ramanujanThetaTerm a (a * c)
          (-((2 * n + 1 : ℕ) : ℤ)) =
        a * ramanujanThetaTerm (a ^ 8 * c ^ 3) c
          (-((n + 1 : ℕ) : ℤ))
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show a * (a * c) = a ^ 2 * c by ring,
        show (a ^ 8 * c ^ 3) * c = a ^ 8 * c ^ 4 by ring,
        mul_pow, mul_pow, mul_pow,
        ← pow_mul a 2 (Nat.choose (2 * n + 1) 2),
        ← pow_mul a 8 (Nat.choose (n + 1) 2),
        ← pow_mul c 4 (Nat.choose (n + 1) 2)]
      have hc := odd_c_exponent n
      have ha := odd_a_exponent n
      calc
        (a ^ (2 * n + 1) * c ^ (2 * n + 1)) *
            (a ^ (2 * Nat.choose (2 * n + 1) 2) *
              c ^ Nat.choose (2 * n + 1) 2) =
          a ^ (2 * n + 1 + 2 * Nat.choose (2 * n + 1) 2) *
            c ^ (2 * n + 1 + Nat.choose (2 * n + 1) 2) := by
          rw [pow_add, pow_add]
          ring
        _ = a ^ (1 + 8 * n + 8 * Nat.choose n 2) *
            c ^ (1 + 5 * n + 4 * Nat.choose n 2) := by
          rw [ha, hc]
          congr 2 <;> omega
        _ = a * (c ^ (n + 1) *
            (a ^ (8 * Nat.choose (n + 1) 2) *
              c ^ (4 * Nat.choose (n + 1) 2))) := by
          have hchoose := RNotes.choose_two_succ n
          rw [hchoose, pow_add, pow_add, pow_add]
          ring

/-- Adding `f(a,ac)` and `f(-a,-ac)` retains precisely the even bilateral
indices.  The proof is a literal reindexing by `k=2n`. -/
theorem theta_even_dissection (a c : ℂ)
    (hbase : ‖a * (a * c)‖ < 1) :
    ramanujanTheta a (a * c) + ramanujanTheta (-a) (-(a * c)) =
      2 * ramanujanTheta (a ^ 4 * c) (a ^ 4 * c ^ 3) := by
  have hfirst : ThetaSummable a (a * c) :=
    thetaSummable_of_norm_mul_lt_one a (a * c) hbase
  have hsecond : ThetaSummable (-a) (-(a * c)) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show (-a) * (-(a * c)) = a * (a * c) by ring] using hbase
  have htargetNorm :
      ‖(a ^ 4 * c) * (a ^ 4 * c ^ 3)‖ < 1 := by
    rw [show (a ^ 4 * c) * (a ^ 4 * c ^ 3) =
      (a * (a * c)) ^ 4 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * (a * c))) hbase (by norm_num)
  have htarget : ThetaSummable (a ^ 4 * c) (a ^ 4 * c ^ 3) :=
    thetaSummable_of_norm_mul_lt_one _ _ htargetNorm
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm a (a * c) k +
      ramanujanThetaTerm (-a) (-(a * c)) k
  have hf : Summable f := hfirst.add hsecond
  let evenSet : Set ℤ := {k | Even k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl evenSet
  have heven :
      (∑' k : evenSet, f k) =
        2 * ramanujanTheta (a ^ 4 * c) (a ^ 4 * c ^ 3) := by
    calc
      (∑' k : evenSet, f k) = ∑' n : ℤ, f (2 * n) := by
        first | exact (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
              | (have hsimpa_aux := (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta evenSet; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta Chapter01.Entry_1_7_8.evenIntEquiv; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta two_mul; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
      _ = ∑' n : ℤ,
          2 * ramanujanThetaTerm (a ^ 4 * c) (a ^ 4 * c ^ 3) n := by
        apply tsum_congr
        intro n
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_even c a n
        rw [show -a * c = -(a * c) by ring] at hneg
        rw [hneg, thetaTerm_even_mul a c n]
        ring
      _ = 2 * ∑' n : ℤ,
          ramanujanThetaTerm (a ^ 4 * c) (a ^ 4 * c ^ 3) n := by
        rw [tsum_mul_left]
      _ = 2 * ramanujanTheta (a ^ 4 * c) (a ^ 4 * c ^ 3) := by
        rw [ramanujanTheta]
  have hodd :
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ evenSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotEven : ¬Even k := by simpa [evenSet] using hk
      rcases Int.even_or_odd k with heven' | ⟨n, hn⟩
      · exact (hnotEven heven').elim
      · have hkform : k = 2 * n + 1 := by omega
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_odd c a n
        rw [show -a * c = -(a * c) by ring] at hneg
        rw [hkform, hneg]
        ring
    calc
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) =
          ∑' _k : {k : ℤ // k ∈ evenSetᶜ}, (0 : ℂ) := tsum_congr hterm
      _ = 0 := tsum_zero
  rw [heven, hodd, add_zero] at hsplit
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a (a * c) n) +
          ∑' n : ℤ, ramanujanThetaTerm (-a) (-(a * c)) n =
        ∑' n : ℤ, f n := (hfirst.tsum_add hsecond).symm
    _ = 2 * ramanujanTheta (a ^ 4 * c) (a ^ 4 * c ^ 3) := hsplit.symm

/-- Subtracting the same two theta series retains precisely the odd
bilateral indices. -/
theorem theta_odd_dissection (a c : ℂ)
    (hbase : ‖a * (a * c)‖ < 1) :
    ramanujanTheta a (a * c) - ramanujanTheta (-a) (-(a * c)) =
      2 * a * ramanujanTheta (a ^ 8 * c ^ 3) c := by
  have hfirst : ThetaSummable a (a * c) :=
    thetaSummable_of_norm_mul_lt_one a (a * c) hbase
  have hsecond : ThetaSummable (-a) (-(a * c)) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show (-a) * (-(a * c)) = a * (a * c) by ring] using hbase
  have htargetNorm : ‖(a ^ 8 * c ^ 3) * c‖ < 1 := by
    rw [show (a ^ 8 * c ^ 3) * c = (a * (a * c)) ^ 4 by ring,
      norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * (a * c))) hbase (by norm_num)
  have htarget : ThetaSummable (a ^ 8 * c ^ 3) c :=
    thetaSummable_of_norm_mul_lt_one _ _ htargetNorm
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm a (a * c) k -
      ramanujanThetaTerm (-a) (-(a * c)) k
  have hf : Summable f := hfirst.sub hsecond
  let oddSet : Set ℤ := {k | Odd k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl oddSet
  have hodd :
      (∑' k : oddSet, f k) =
        2 * a * ramanujanTheta (a ^ 8 * c ^ 3) c := by
    calc
      (∑' k : oddSet, f k) = ∑' n : ℤ, f (2 * n + 1) := by
        first | exact (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
              | (have hsimpa_aux := (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta oddSet; simpa [oddSet] using (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm)
              | simpa [oddSet] using (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
      _ = ∑' n : ℤ,
          2 * a * ramanujanThetaTerm (a ^ 8 * c ^ 3) c n := by
        apply tsum_congr
        intro n
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_odd c a n
        rw [show -a * c = -(a * c) by ring] at hneg
        rw [hneg, thetaTerm_odd_mul a c n]
        ring
      _ = (2 * a) * ∑' n : ℤ,
          ramanujanThetaTerm (a ^ 8 * c ^ 3) c n := by
        rw [tsum_mul_left]
      _ = 2 * a * ramanujanTheta (a ^ 8 * c ^ 3) c := by
        rw [ramanujanTheta]
  have heven :
      (∑' k : {k : ℤ // k ∈ oddSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ oddSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotOdd : ¬Odd k := by simpa [oddSet] using hk
      rcases Int.even_or_odd k with ⟨n, hn⟩ | hodd'
      · have hkform : k = 2 * n := by omega
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_even c a n
        rw [show -a * c = -(a * c) by ring] at hneg
        rw [hkform, hneg]
        ring
      · exact (hnotOdd hodd').elim
    calc
      (∑' k : {k : ℤ // k ∈ oddSetᶜ}, f k) =
          ∑' _k : {k : ℤ // k ∈ oddSetᶜ}, (0 : ℂ) := tsum_congr hterm
      _ = 0 := tsum_zero
  rw [hodd, heven, add_zero] at hsplit
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a (a * c) n) -
          ∑' n : ℤ, ramanujanThetaTerm (-a) (-(a * c)) n =
        ∑' n : ℤ, f n := (hfirst.tsum_sub hsecond).symm
    _ = 2 * a * ramanujanTheta (a ^ 8 * c ^ 3) c := hsplit.symm

/-- Ramanujan's bilateral theta function is symmetric in its two
parameters; the reindexing is the involution `n -> -n`. -/
theorem ramanujanTheta_symm (a b : ℂ) :
    ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a b n) =
        ∑' n : ℤ, ramanujanThetaTerm a b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm a b)).symm
    _ = ∑' n : ℤ, ramanujanThetaTerm b a n := by
      exact tsum_congr fun n => ramanujanThetaTerm_swap_neg a b n

/-! ## The source's two successive parity dissections -/

/-- The first dissection removes the square root `w^2=i` from the weighted
theta combination produced by the two Jacobi products. -/
theorem first_weighted_dissection
    (q w : ℂ) (hq : chapterDomain q) (hw : w ^ 2 = Complex.I) :
    (1 - w) * ramanujanTheta w (-(Complex.I * w) * q) +
        (1 + w) * ramanujanTheta (-w) ((Complex.I * w) * q) =
      2 * (ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
        Complex.I * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q)) := by
  let c : ℂ := -Complex.I * q
  have hbase : ‖w * (w * c)‖ < 1 := by
    have hprod : w * (w * c) = q := by
      dsimp [c]
      rw [show w * (w * (-Complex.I * q)) = w ^ 2 * (-Complex.I) * q by ring,
        hw]
      simp
    rw [hprod]
    exact hq
  have he := theta_even_dissection w c hbase
  have ho := theta_odd_dissection w c hbase
  have hw4 : w ^ 4 = -1 := by
    rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw]
    simp
  have hw8 : w ^ 8 = 1 := by rw [show w ^ 8 = (w ^ 4) ^ 2 by ring, hw4]; norm_num
  have hnegI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by
    calc
      (-Complex.I : ℂ) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = (-1 : ℂ) * (-Complex.I) := by
        rw [show (-Complex.I : ℂ) ^ 2 = -1 by simp]
      _ = Complex.I := by ring
  have hsecond : w * c = -(Complex.I * w) * q := by
    dsimp [c]
    ring
  have heA : w ^ 4 * c = Complex.I * q := by rw [hw4]; dsimp [c]; ring
  have heB : w ^ 4 * c ^ 3 = -Complex.I * q ^ 3 := by
    rw [hw4]
    dsimp [c]
    rw [mul_pow, hnegI3]
    ring
  have hoA : w ^ 8 * c ^ 3 = Complex.I * q ^ 3 := by
    rw [hw8]
    dsimp [c]
    rw [mul_pow, hnegI3]
    ring
  have he' :
      ramanujanTheta w (-(Complex.I * w) * q) +
          ramanujanTheta (-w) ((Complex.I * w) * q) =
        2 * ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) := by
    rw [hsecond, heA, heB] at he
    convert he using 1 <;> (try rfl) <;> ring
  have ho' :
      ramanujanTheta w (-(Complex.I * w) * q) -
          ramanujanTheta (-w) ((Complex.I * w) * q) =
        2 * w * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q) := by
    rw [hsecond, hoA] at ho
    dsimp [c] at ho
    convert ho using 1 <;> (try rfl) <;> ring
  calc
    (1 - w) * ramanujanTheta w (-(Complex.I * w) * q) +
          (1 + w) * ramanujanTheta (-w) ((Complex.I * w) * q) =
        (ramanujanTheta w (-(Complex.I * w) * q) +
          ramanujanTheta (-w) ((Complex.I * w) * q)) -
        w * (ramanujanTheta w (-(Complex.I * w) * q) -
          ramanujanTheta (-w) ((Complex.I * w) * q)) := by ring
    _ = 2 * ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
        w * (2 * w * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q)) := by
      rw [he', ho']
    _ = 2 * (ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
        Complex.I * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q)) := by
      rw [show w * (2 * w * ramanujanTheta (Complex.I * q ^ 3)
          (-Complex.I * q)) =
        2 * w ^ 2 * ramanujanTheta (Complex.I * q ^ 3)
          (-Complex.I * q) by ring, hw]
      ring

/-- The second dissection identifies the two root-free theta series with
the two theta functions printed in Entry 2.3.4. -/
theorem second_weighted_dissection (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
        Complex.I * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q) =
      (1 - Complex.I) * signedRightNumerator q := by
  let a : ℂ := Complex.I * q
  let c : ℂ := -q ^ 2
  have hbase : ‖a * (a * c)‖ < 1 := by
    have hprod : a * (a * c) = q ^ 4 := by
      have hII : Complex.I * Complex.I = (-1 : ℂ) := by simp
      dsimp [a, c]
      rw [show Complex.I * q * (Complex.I * q * -q ^ 2) =
        -(Complex.I * Complex.I) * q ^ 4 by ring, hII]
      ring
    rw [hprod, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have he := theta_even_dissection a c hbase
  have ho := theta_odd_dissection a c hbase
  have heA : a ^ 4 * c = -q ^ 6 := by
    dsimp [a, c]
    rw [mul_pow, show Complex.I ^ 4 = (1 : ℂ) by norm_num]
    ring
  have heB : a ^ 4 * c ^ 3 = -q ^ 10 := by
    dsimp [a, c]
    rw [mul_pow, show Complex.I ^ 4 = (1 : ℂ) by norm_num]
    ring
  have hoA : a ^ 8 * c ^ 3 = -q ^ 14 := by
    dsimp [a, c]
    rw [mul_pow, show Complex.I ^ 8 = (1 : ℂ) by
      rw [show Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 by ring,
        show Complex.I ^ 2 = (-1 : ℂ) by simp]
      norm_num]
    ring
  have hsecond : a * c = -Complex.I * q ^ 3 := by
    dsimp [a, c]
    ring
  have he' :
      ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) +
          ramanujanTheta (-Complex.I * q) (Complex.I * q ^ 3) =
        2 * ramanujanTheta (-q ^ 6) (-q ^ 10) := by
    rw [hsecond, heA, heB] at he
    dsimp [a, c] at he
    convert he using 1 <;> (try rfl) <;> ring
  have ho' :
      ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
          ramanujanTheta (-Complex.I * q) (Complex.I * q ^ 3) =
        2 * Complex.I * q * ramanujanTheta (-q ^ 14) (-q ^ 2) := by
    rw [hsecond, hoA] at ho
    dsimp [a, c] at ho
    convert ho using 1 <;> (try rfl) <;> ring
  have hswap :
      ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q) =
        ramanujanTheta (-Complex.I * q) (Complex.I * q ^ 3) :=
    ramanujanTheta_symm _ _
  have htargetSwap :
      ramanujanTheta (-q ^ 14) (-q ^ 2) =
        ramanujanTheta (-q ^ 2) (-q ^ 14) :=
    ramanujanTheta_symm _ _
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [show 2 *
      (ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
        Complex.I * ramanujanTheta (Complex.I * q ^ 3) (-Complex.I * q)) =
      (1 - Complex.I) *
          (ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) +
            ramanujanTheta (-Complex.I * q) (Complex.I * q ^ 3)) +
        (1 + Complex.I) *
          (ramanujanTheta (Complex.I * q) (-Complex.I * q ^ 3) -
            ramanujanTheta (-Complex.I * q) (Complex.I * q ^ 3)) by
    rw [hswap]
    simp
    ring,
    he', ho', htargetSwap]
  unfold signedRightNumerator
  have hcoef : (1 + Complex.I) * Complex.I = -(1 - Complex.I) := by
    calc
      (1 + Complex.I) * Complex.I = Complex.I + Complex.I ^ 2 := by ring
      _ = Complex.I - 1 := by rw [show Complex.I ^ 2 = (-1 : ℂ) by simp]; ring
      _ = -(1 - Complex.I) := by ring
  rw [show (1 + Complex.I) *
      (2 * Complex.I * q * ramanujanTheta (-q ^ 2) (-q ^ 14)) =
      -2 * (1 - Complex.I) * q * ramanujanTheta (-q ^ 2) (-q ^ 14) by
    calc
      (1 + Complex.I) *
          (2 * Complex.I * q * ramanujanTheta (-q ^ 2) (-q ^ 14)) =
        2 * ((1 + Complex.I) * Complex.I) * q *
          ramanujanTheta (-q ^ 2) (-q ^ 14) := by ring
      _ = 2 * (-(1 - Complex.I)) * q *
          ramanujanTheta (-q ^ 2) (-q ^ 14) := by rw [hcoef]
      _ = -2 * (1 - Complex.I) * q *
          ramanujanTheta (-q ^ 2) (-q ^ 14) := by ring]
  ring

/-- The complete bilateral theta calculation in the source, now expressed
without fractional powers. -/
theorem weighted_theta_eq_signedRightNumerator
    (q w : ℂ) (hq : chapterDomain q) (hw : w ^ 2 = Complex.I) :
    (1 - w) * ramanujanTheta w (-(Complex.I * w) * q) +
        (1 + w) * ramanujanTheta (-w) ((Complex.I * w) * q) =
      2 * (1 - Complex.I) * signedRightNumerator q := by
  rw [first_weighted_dissection q w hq hw,
    second_weighted_dissection q hq]
  ring

/-! ## Jacobi products and final assembly -/

/-- Restoring the first factors `1+w` and `1-w` converts the two product
cross-terms into the two theta series in the weighted dissection. -/
theorem product_cross_eq_signedRightNumerator
    (q w : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hw : w ^ 2 = Complex.I) :
    qPochhammerInfinity q q *
        (qPochhammerInfinity (Complex.I * (w * q)) q *
            qPochhammerInfinity (-(w * q)) q +
          qPochhammerInfinity (-(Complex.I * (w * q))) q *
            qPochhammerInfinity (w * q) q) =
      2 * signedRightNumerator q := by
  have hw0 : w ≠ 0 := by
    intro hwz
    rw [hwz] at hw
    have hzero : (0 : ℂ) = Complex.I := by simpa using hw
    exact Complex.I_ne_zero hzero.symm
  have hb0 : -(Complex.I * w) * q ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by simp) hw0)) hq0
  have hab : w * (-(Complex.I * w) * q) = q := by
    rw [show w * (-(Complex.I * w) * q) = -Complex.I * w ^ 2 * q by ring,
      hw]
    simp
  have htheta1 := ramanujanTheta_eq_thetaProduct
    w (-(Complex.I * w) * q) hw0 hb0 (by rw [hab]; exact hq)
  have htheta1' :
      ramanujanTheta w (-(Complex.I * w) * q) =
        qPochhammerInfinity (-w) q *
          qPochhammerInfinity (Complex.I * w * q) q *
          qPochhammerInfinity q q := by
    rw [htheta1, ramanujanThetaProduct, hab]
    congr 2 <;> ring
  have htheta2 := ramanujanTheta_eq_thetaProduct
    (-w) ((Complex.I * w) * q) (neg_ne_zero.mpr hw0)
      (mul_ne_zero (mul_ne_zero (by simp) hw0) hq0) (by
        simpa [show (-w) * ((Complex.I * w) * q) = q by
          rw [show (-w) * ((Complex.I * w) * q) =
            -Complex.I * w ^ 2 * q by ring, hw]
          simp, chapterDomain] using hq)
  have htheta2' :
      ramanujanTheta (-w) ((Complex.I * w) * q) =
        qPochhammerInfinity w q *
          qPochhammerInfinity (-(Complex.I * w) * q) q *
          qPochhammerInfinity q q := by
    rw [htheta2, ramanujanThetaProduct]
    have hprod : (-w) * ((Complex.I * w) * q) = q := by
      rw [show (-w) * ((Complex.I * w) * q) =
        -Complex.I * w ^ 2 * q by ring, hw]
      simp
    rw [hprod]
    congr 2 <;> ring
  have hshiftNeg := qPochhammerInfinity_eq_finite_mul_shift (-w) q hq 1
  have hshiftPos := qPochhammerInfinity_eq_finite_mul_shift w q hq 1
  have hcross1 :
      (1 + w) *
          (qPochhammerInfinity q q *
            qPochhammerInfinity (Complex.I * (w * q)) q *
            qPochhammerInfinity (-(w * q)) q) =
        ramanujanTheta w (-(Complex.I * w) * q) := by
    rw [htheta1']
    have hs : qPochhammerInfinity (-w) q =
        (1 + w) * qPochhammerInfinity (-(w * q)) q := by
      calc
        qPochhammerInfinity (-w) q =
            RNotes.Upstream.finiteQPoch (-w) q 1 *
              qPochhammerInfinity (-w * q ^ 1) q := hshiftNeg
        _ = (1 + w) * qPochhammerInfinity (-(w * q)) q := by simp
    rw [hs]
    ring
  have hcross2 :
      (1 - w) *
          (qPochhammerInfinity q q *
            qPochhammerInfinity (-(Complex.I * (w * q))) q *
            qPochhammerInfinity (w * q) q) =
        ramanujanTheta (-w) ((Complex.I * w) * q) := by
    rw [htheta2']
    have hs : qPochhammerInfinity w q =
        (1 - w) * qPochhammerInfinity (w * q) q := by
      calc
        qPochhammerInfinity w q =
            RNotes.Upstream.finiteQPoch w q 1 *
              qPochhammerInfinity (w * q ^ 1) q := hshiftPos
        _ = (1 - w) * qPochhammerInfinity (w * q) q := by simp
    rw [hs]
    ring
  have hweighted := weighted_theta_eq_signedRightNumerator q w hq hw
  have hI : (1 - Complex.I : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    norm_num at hre
  apply mul_left_cancel₀ hI
  calc
    (1 - Complex.I) *
          (qPochhammerInfinity q q *
            (qPochhammerInfinity (Complex.I * (w * q)) q *
                qPochhammerInfinity (-(w * q)) q +
              qPochhammerInfinity (-(Complex.I * (w * q))) q *
                qPochhammerInfinity (w * q) q)) =
        (1 - w) *
            ((1 + w) *
              (qPochhammerInfinity q q *
                qPochhammerInfinity (Complex.I * (w * q)) q *
                qPochhammerInfinity (-(w * q)) q)) +
          (1 + w) *
            ((1 - w) *
              (qPochhammerInfinity q q *
                qPochhammerInfinity (-(Complex.I * (w * q))) q *
                qPochhammerInfinity (w * q) q)) := by
      rw [← hw]
      ring
    _ = (1 - w) * ramanujanTheta w (-(Complex.I * w) * q) +
          (1 + w) * ramanujanTheta (-w) ((Complex.I * w) * q) := by
      rw [hcross1, hcross2]
    _ = 2 * (1 - Complex.I) * signedRightNumerator q := hweighted
    _ = (1 - Complex.I) * (2 * signedRightNumerator q) := by ring

/-- The Euler products adjacent to the source series are exactly
`phi(-q^2)`. -/
theorem denominatorProduct_eq_phiNeg_sq (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q q * qPochhammerInfinity (-q) (q ^ 2) =
      Chapter01.Entry_1_4_9.phiNeg (q ^ 2) := by
  have hq2 : Entry_2_3_2.chapterDomain (q ^ 2) := by
    exact Chapter01.Heine.norm_sq_lt_one q hq
  have h := Entry_2_3_2.rootProduct_eq_phiNeg (q ^ 2) q hq2 rfl
  simpa [mul_comm] using h

/-- Denominator-cleared signed identity away from the regular endpoint. -/
theorem signedCrossMultipliedIdentity_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * signedLeftSeries q =
      signedRightNumerator q := by
  rcases IsAlgClosed.exists_pow_nat_eq Complex.I
    (by norm_num : 0 < 2) with ⟨w, hw⟩
  have hw' : w ^ 2 = Complex.I := by simpa using hw
  let z : ℂ := w * q
  have hz : z ^ 2 = Complex.I * q ^ 2 := by
    dsimp [z]
    rw [mul_pow, hw']
  have hsears := twice_product_mul_signedLeftSeries q z hq hq0 hz
  have hproducts := product_cross_eq_signedRightNumerator q w hq hq0 hw'
  have hden := denominatorProduct_eq_phiNeg_sq q hq
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    2 * (Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * signedLeftSeries q) =
        qPochhammerInfinity q q *
          (2 * qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q) := by
      rw [← hden]
      ring
    _ = qPochhammerInfinity q q *
        (qPochhammerInfinity (Complex.I * (w * q)) q *
            qPochhammerInfinity (-(w * q)) q +
          qPochhammerInfinity (-(Complex.I * (w * q))) q *
            qPochhammerInfinity (w * q) q) := by
      simpa [z] using congrArg (fun x => qPochhammerInfinity q q * x) hsears
    _ = 2 * signedRightNumerator q := hproducts

/-! ## Endpoint, convergence, and return from `q -> -q` -/

@[simp] theorem signedLeftTerm_zero_succ (n : ℕ) :
    signedLeftTerm 0 (n + 1) = 0 := by
  unfold signedLeftTerm
  have hexp : (n + 1) ^ 2 + (n + 1) ≠ 0 := by omega
  rw [zero_pow hexp]
  ring

@[simp] theorem signedLeftSeries_zero : signedLeftSeries 0 = 1 := by
  rw [signedLeftSeries, tsum_eq_single 0]
  · simp [signedLeftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact signedLeftTerm_zero_succ n

/-- Entry 2.3.4 after the preliminary sign substitution, in
denominator-cleared form. -/
theorem signedCrossMultipliedIdentity (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * signedLeftSeries q =
      signedRightNumerator q := by
  by_cases hq0 : q = 0
  · subst q
    rw [signedLeftSeries_zero]
    simp [signedRightNumerator, Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero]
  · exact signedCrossMultipliedIdentity_of_ne_zero q hq hq0

/-- The signed source series is absolutely summable on the complete chapter
disk.  Away from zero this is inherited from the quadratically decaying
Sears series; the zero endpoint has finite support. -/
theorem signedLeftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (signedLeftTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact signedLeftTerm_zero_succ n
  · have hq2 : ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq
    have hq3norm : ‖-q ^ 3‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hD : DenominatorAdmissible q (q ^ 2) := by
      intro n
      exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        q (q ^ 2) hq hq2 n
    have hE : DenominatorAdmissible (-q ^ 3) (q ^ 2) := by
      intro n
      exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (-q ^ 3) (q ^ 2) hq3norm hq2 n
    have hs := limitingLeft_summable
      (Complex.I * q) (-(Complex.I * q)) q (-q ^ 3) (q ^ 2) hq2 hD hE
    have hscaled : Summable (fun n : ℕ => (1 + q) * signedLeftTerm q n) :=
      hs.congr fun n => limitingLeftTerm_eq_scaled_signedLeftTerm q hq n
    have h1q : 1 + q ≠ 0 := by
      intro heq
      have hqm : q = -1 := by linear_combination heq
      rw [hqm] at hq
      norm_num [chapterDomain] at hq
    exact (summable_mul_left_iff h1q).mp hscaled

/-- Negating the signed summand recovers the summand printed in the entry.
The exponent `n^2+n` is even while `2n+1` is odd. -/
theorem signedLeftTerm_neg (q : ℂ) (n : ℕ) :
    signedLeftTerm (-q) n = leftTerm q n := by
  have heven : Even (n ^ 2 + n) := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_mul_succ_self n
  have hodd : Odd (2 * n + 1) := by simp
  unfold signedLeftTerm leftTerm
  rw [heven.neg_pow, hodd.neg_pow]
  congr 1 <;> ring

theorem signedLeftSeries_neg (q : ℂ) :
    signedLeftSeries (-q) = leftSeries q := by
  rw [signedLeftSeries, leftSeries]
  exact tsum_congr fun n => signedLeftTerm_neg q n

/-- The printed series is therefore absolutely summable on `|q|<1`. -/
theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hs := signedLeftTerm_summable (-q) (by simpa [chapterDomain] using hq)
  exact hs.congr fun n => signedLeftTerm_neg q n

theorem signedRightNumerator_neg (q : ℂ) :
    signedRightNumerator (-q) = rightNumerator q := by
  unfold signedRightNumerator rightNumerator
  congr 1 <;> ring_nf

/-- Denominator-cleared Entry 2.3.4. -/
theorem crossMultipliedIdentity (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2) * leftSeries q =
      rightNumerator q := by
  have hsigned := signedCrossMultipliedIdentity (-q)
    (by simpa [chapterDomain] using hq)
  rw [signedLeftSeries_neg, signedRightNumerator_neg] at hsigned
  simpa using hsigned

/-- Source-fidelity certificate: after `q -> -q`, it records the precise
limiting Sears bridge and the two elementary theta dissections using an
algebraic square root of `i`. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ∃ w : ℂ, w ^ 2 = Complex.I ∧
      qPochhammerInfinity (-q) (q ^ 2) * signedLeftSeries q =
        qPochhammerInfinity (Complex.I * q ^ 2) (q ^ 2) *
          evenBinomialSeries q (w * q) ∧
      (1 - w) * ramanujanTheta w (-(Complex.I * w) * q) +
          (1 + w) * ramanujanTheta (-w) ((Complex.I * w) * q) =
        2 * (1 - Complex.I) * signedRightNumerator q := by
  rcases IsAlgClosed.exists_pow_nat_eq Complex.I
    (by norm_num : 0 < 2) with ⟨w, hw⟩
  have hw' : w ^ 2 = Complex.I := by simpa using hw
  have hz : (w * q) ^ 2 = Complex.I * q ^ 2 := by rw [mul_pow, hw']
  exact ⟨w, hw', searsBridge q (w * q) hq hq0 hz,
    weighted_theta_eq_signedRightNumerator q w hq hw'⟩

/-- The exact source theorem. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hq2 : Entry_2_3_2.chapterDomain (q ^ 2) :=
    Chapter01.Heine.norm_sq_lt_one q hq
  have hphi := Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2
  rw [statement]
  exact (eq_div_iff hphi).2 (by
    simpa [mul_comm] using crossMultipliedIdentity q hq)

end RNotes.PartII.Chapter02.Entry_2_3_4


