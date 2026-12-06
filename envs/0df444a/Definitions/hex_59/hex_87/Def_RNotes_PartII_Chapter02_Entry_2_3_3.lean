-- Prove2me | Definitions.hex_59.hex_87.Def_RNotes_PartII_Chapter02_Entry_2_3_3
-- name    : RNotes_PartII_Chapter02_Entry_2_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:13:31.1565+00:00
-- url     : https://prove2.me/theorems/5987d8de-733a-5c29-886a-0a916fc10726
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_3_3
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_3_3 of the rnote repository at 10f18208.

import Definitions.hex_33.hex_b7.Def_RNotes_PartII_Chapter02_Entry_2_3_2
import Definitions.hex_08.hex_e2.Def_RNotes_PartII_Chapter02_Entry_2_2_1
import Definitions.hex_8a.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_7_5

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.3.3

Entry 2.3.3, notebook page 35, states that for `|q|<1`,

    sum n>=0 (-q;q)_n^2 q^(n(n+1)/2)
      / ((q;q)_n (q;q^2)_(n+1)) = psi(q^2) / phi(-q).

The source specializes limiting Sears--Thomae at
`A=B=-q`, `D=q^(3/2)`, and `E=-q^(3/2)`, and then reuses the odd half of
calculation (2.3.3).  We represent the half powers by algebraic roots
`r^2=q` and `z^2=r`.  No fractional or negative exponent enters the formal
statement.  The transformed Sears series becomes the odd part of a
q-binomial series with base `r`; subtracting its values at `z` and `-z`
projects onto those coefficients.  The matching subtraction of two Jacobi
theta series is reindexed directly onto the defining series for `psi(q^2)`.
The auxiliary roots then disappear through product parity, and `q=0` is
handled before roots are chosen.
-/

namespace RNotes.PartII.Chapter02.Entry_2_3_3

open RNotes
open SearsThomae
open LimitingSearsThomae
open Filter
open scoped Topology

/-- The surrounding Chapter 2 analytic convention. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The summand printed in Entry 2.3.3. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (-q) q n) ^ 2 *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))

/-- The source series. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 2.3.3 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Chapter01.Entry_1_6_6.psi (q ^ 2) /
      Chapter01.Entry_1_4_9.phiNeg q

/-- The chapter disk makes every printed denominator nonzero. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0) ∧
      (∀ n : ℕ,
        RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0) ∧
      Chapter01.Entry_1_4_9.phiNeg q ≠ 0 := by
  simpa [chapterDomain, Chapter01.Entry_1_7_5.chapterDomain] using
    Chapter01.Entry_1_7_5.sourceDenominators q hq

/-! ## The specialized limiting Sears transformation -/

/-- The paired root denominators in Sears have base `q^2` and initial
parameter `q^3`. -/
theorem finite_three_half_pair (q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q * r) q n *
        RNotes.Upstream.finiteQPoch (-(q * r)) q n =
      RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  have hpair := Chapter01.Entry_1_4_6.finitePoch_mul_neg (q * r) q n
  rw [show (q * r) ^ 2 = q ^ 3 by rw [mul_pow, hr]; ring] at hpair
  exact hpair

/-- Splitting the initial odd factor identifies the denominator printed in
the entry. -/
theorem finite_odd_succ (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) =
      (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  convert Entry_2_2_1.finitePochhammer_succ_eq_initial_mul_shift
    q (q ^ 2) n using 1 <;> (try rfl)
  all_goals ring

/-- One specialized Sears left term is `(1-q)` times the printed term. -/
theorem limitingLeftTerm_eq_scaled_leftTerm
    (q r : ℂ) (hr : r ^ 2 = q) (hq : chapterDomain q) (n : ℕ) :
    limitingLeftTerm (-q) (-q) (q * r) (-(q * r)) q n =
      (1 - q) * leftTerm q n := by
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hq2 := Chapter01.Heine.norm_sq_lt_one q hq
  have hodd :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 (n + 1)
  have hpair := finite_three_half_pair q r hr n
  have hsplit := finite_odd_succ q n
  have hsplit0 :
      (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n ≠ 0 := by
    rw [← hsplit]
    exact hodd
  have hone := (mul_ne_zero_iff.mp hsplit0).1
  have hthree := (mul_ne_zero_iff.mp hsplit0).2
  have hratio :
      q * r * -(q * r) / ((-q) * (-q)) = -q := by
    have hq0_or : q = 0 ∨ q ≠ 0 := eq_or_ne q 0
    rcases hq0_or with rfl | hq0
    · simp
    · field_simp [hq0]
      rw [hr]
  have hpower :
      (-1 : ℂ) ^ n * (-q) ^ n * q ^ Nat.choose n 2 =
        q ^ RNotesQseries.triangular n := by
    rw [show (-q) ^ n = (-1 : ℂ) ^ n * q ^ n by
      rw [show -q = (-1 : ℂ) * q by ring, mul_pow]]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [show RNotesQseries.triangular n = Nat.choose n 2 + n by
      rw [RNotesQseries.triangular,
        RNotes.forward_triangular_eq_choose_add], pow_add]
    calc
      (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * q ^ n) *
            q ^ Nat.choose n 2 =
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (q ^ Nat.choose n 2 * q ^ n) := by ring
      _ = q ^ Nat.choose n 2 * q ^ n := by rw [hsign]; ring
  unfold limitingLeftTerm leftTerm
  rw [hratio]
  have hden :
      RNotes.Upstream.finiteQPoch q q n *
          RNotes.Upstream.finiteQPoch (q * r) q n *
          RNotes.Upstream.finiteQPoch (-(q * r)) q n =
        RNotes.Upstream.finiteQPoch q q n *
          RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
    rw [mul_assoc, hpair]
  calc
    (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-q) q n *
            RNotes.Upstream.finiteQPoch (-q) q n /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch (q * r) q n *
            RNotes.Upstream.finiteQPoch (-(q * r)) q n) *
          (-q) ^ n * q ^ Nat.choose n 2 =
        (RNotes.Upstream.finiteQPoch (-q) q n) ^ 2 *
          q ^ RNotesQseries.triangular n /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) := by
      rw [← hpower, hden]
      ring
    _ = (1 - q) *
          ((RNotes.Upstream.finiteQPoch (-q) q n) ^ 2 *
            q ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch q q n *
              RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1))) := by
      rw [hsplit]
      field_simp [hEuler, hodd, hone, hthree]

/-- The complete specialized Sears left series is the printed series scaled
by its missing initial odd factor. -/
theorem limitingLeft_eq_scaled_leftSeries
    (q r : ℂ) (hr : r ^ 2 = q) (hq : chapterDomain q) :
    limitingLeft (-q) (-q) (q * r) (-(q * r)) q =
      (1 - q) * leftSeries q := by
  rw [limitingLeft, leftSeries, ← tsum_mul_left]
  exact tsum_congr fun n => limitingLeftTerm_eq_scaled_leftTerm q r hr hq n

/-! ## Odd q-binomial projection -/

/-- The odd-index part of the half-base q-binomial series. -/
noncomputable def oddBinomialSeries (r z : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialTerm (-1) r z (2 * n + 1)

/-- The source's two finite half-base factorizations at an odd length. -/
theorem finite_half_base_products_odd
    (q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-1) r (2 * n + 1) =
        2 * RNotes.Upstream.finiteQPoch (-r) q n *
          RNotes.Upstream.finiteQPoch (-q) q n ∧
      RNotes.Upstream.finiteQPoch r r (2 * n + 1) =
        (1 - r) * RNotes.Upstream.finiteQPoch (q * r) q n *
          RNotes.Upstream.finiteQPoch q q n := by
  constructor
  · have hodd := Chapter01.Entry_1_7_1.finitePoch_odd_split 1 r n
    have heven := Chapter01.Entry_1_4_6.finitePoch_even_odd (-r) r n
    calc
      RNotes.Upstream.finiteQPoch (-1) r (2 * n + 1) =
          (1 + 1) * RNotes.Upstream.finiteQPoch (1 * -r) r (2 * n) := hodd
      _ = 2 * RNotes.Upstream.finiteQPoch (-r) r (2 * n) := by ring
      _ = 2 * (RNotes.Upstream.finiteQPoch (-r) (r ^ 2) n *
          RNotes.Upstream.finiteQPoch ((-r) * r) (r ^ 2) n) := by
        rw [heven]
      _ = 2 * RNotes.Upstream.finiteQPoch (-r) q n *
          RNotes.Upstream.finiteQPoch (-q) q n := by
        rw [hr, show -r * r = -q by rw [← hr]; ring]
        ring
  · have hodd := Chapter01.Entry_1_7_1.finitePoch_odd_split (-r) r n
    have heven := Chapter01.Entry_1_4_6.finitePoch_even_odd (r ^ 2) r n
    calc
      RNotes.Upstream.finiteQPoch r r (2 * n + 1) =
          (1 + -r) * RNotes.Upstream.finiteQPoch ((-r) * -r) r (2 * n) := by
        simpa only [neg_neg] using hodd
      _ = (1 - r) * RNotes.Upstream.finiteQPoch (r ^ 2) r (2 * n) := by
        congr 1
        all_goals ring
      _ = (1 - r) *
          (RNotes.Upstream.finiteQPoch (r ^ 2) (r ^ 2) n *
            RNotes.Upstream.finiteQPoch (r ^ 2 * r) (r ^ 2) n) := by
        rw [heven]
      _ = (1 - r) * RNotes.Upstream.finiteQPoch (q * r) q n *
          RNotes.Upstream.finiteQPoch q q n := by
        rw [hr]
        ring

/-- A specialized transformed Sears term becomes an odd q-binomial
coefficient after multiplication by `2z`. -/
theorem two_z_mul_limitingRightTerm_eq_oddBinomialTerm
    (q r z : ℂ) (hr : r ^ 2 = q) (hz : z ^ 2 = r)
    (hq : chapterDomain q) (n : ℕ) :
    2 * z * limitingRightTerm (-q) (-q) (q * r) (-(q * r)) q n =
      (1 - r) * qBinomialTerm (-1) r z (2 * n + 1) := by
  have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr
  have hrden := finiteEulerPochhammer_ne_zero r hrnorm (2 * n + 1)
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hqrnorm : ‖q * r‖ < 1 := by
    rw [norm_mul]
    have hpos : 0 < (1 - ‖q‖) * (1 - ‖r‖) :=
      mul_pos (sub_pos.mpr hq) (sub_pos.mpr hrnorm)
    nlinarith [norm_nonneg q, norm_nonneg r]
  have hqr :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q * r) q hqrnorm hq n
  have hproducts := finite_half_base_products_odd q r hr n
  have h1r : 1 - r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : ‖r‖ = 1 := by rw [← h]; norm_num
    linarith
  have hzpow : z ^ (2 * n + 1) = z * r ^ n := by
    rw [pow_add, pow_mul, hz]
    ring
  have hratio₁ : q * r / (-q) = -r := by
    rw [← hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · field_simp [hr0]
  have hratio₂ : -(q * r) / (-q) = r := by
    rw [← hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · field_simp [hr0]
  unfold limitingRightTerm qBinomialTerm qBinomialCoefficient
  rw [hratio₁, hratio₂, hproducts.1, hproducts.2, hzpow]
  field_simp [hrden, hEuler, hqr, h1r]

/-- The transformed Sears series is the odd q-binomial series after the
same denominator-free scaling. -/
theorem two_z_mul_limitingRight_eq_oddBinomialSeries
    (q r z : ℂ) (hr : r ^ 2 = q) (hz : z ^ 2 = r)
    (hq : chapterDomain q) :
    2 * z * limitingRight (-q) (-q) (q * r) (-(q * r)) q =
      (1 - r) * oddBinomialSeries r z := by
  rw [limitingRight, oddBinomialSeries, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n =>
    two_z_mul_limitingRightTerm_eq_oddBinomialTerm q r z hr hz hq n

/-- Subtracting the q-binomial series at opposite arguments kills every
even coefficient and doubles every odd coefficient. -/
theorem qBinomial_odd_projection (r z : ℂ)
    (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    qBinomialSeries (-1) r z - qBinomialSeries (-1) r (-z) =
      2 * oddBinomialSeries r z := by
  have hs := qBinomialSeries_summable (-1) r z hr hz
  have hsn := qBinomialSeries_summable (-1) r (-z) hr (by simpa using hz)
  have hse : Summable (fun n : ℕ => qBinomialTerm (-1) r z (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hso : Summable (fun n : ℕ => qBinomialTerm (-1) r z (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsne : Summable (fun n : ℕ => qBinomialTerm (-1) r (-z) (2 * n)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsno : Summable (fun n : ℕ =>
      qBinomialTerm (-1) r (-z) (2 * n + 1)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd (f := qBinomialTerm (-1) r z) hse hso
  have hsplitNeg :=
    tsum_even_add_odd (f := qBinomialTerm (-1) r (-z)) hsne hsno
  rw [qBinomialSeries, qBinomialSeries, ← hsplit, ← hsplitNeg]
  have heven :
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n)) =
        ∑' n : ℕ, qBinomialTerm (-1) r z (2 * n) :=
    tsum_congr (Entry_2_3_2.qBinomialTerm_neg_even r z)
  have hodd :
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n + 1)) =
        -(∑' n : ℕ, qBinomialTerm (-1) r z (2 * n + 1)) := by
    calc
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n + 1)) =
          ∑' n : ℕ, -qBinomialTerm (-1) r z (2 * n + 1) :=
        tsum_congr (Entry_2_3_2.qBinomialTerm_neg_odd r z)
      _ = -(∑' n : ℕ, qBinomialTerm (-1) r z (2 * n + 1)) := by
        rw [tsum_neg]
  rw [heven, hodd, oddBinomialSeries]
  ring

/-- The q-binomial theorem converts the odd projection to a difference of
two product squares. -/
theorem oddBinomial_product_cross
    (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    2 * qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
        oddBinomialSeries r z =
      qPochhammerInfinity (-z) r ^ 2 -
        qPochhammerInfinity z r ^ 2 := by
  have hprojection := qBinomial_odd_projection r z hr hz
  have hplus := qBinomialTheorem (-1) r z hr hz
  have hminus := qBinomialTheorem (-1) r (-z) hr (by simpa using hz)
  have hplus' :
      qBinomialSeries (-1) r z =
        qPochhammerInfinity (-z) r / qPochhammerInfinity z r := by
    simpa using hplus
  have hminus' :
      qBinomialSeries (-1) r (-z) =
        qPochhammerInfinity z r / qPochhammerInfinity (-z) r := by
    simpa using hminus
  rw [hplus', hminus'] at hprojection
  have hz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one z r hz hr
  have hnegz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-z) r (by simpa using hz) hr
  calc
    2 * qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          oddBinomialSeries r z =
        qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          (2 * oddBinomialSeries r z) := by ring
    _ = qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          (qPochhammerInfinity (-z) r / qPochhammerInfinity z r -
            qPochhammerInfinity z r /
              qPochhammerInfinity (-z) r) := by rw [← hprojection]
    _ = qPochhammerInfinity (-z) r ^ 2 -
          qPochhammerInfinity z r ^ 2 := by
      field_simp [hz0, hnegz0]

/-! ## Elementary odd projection of the symmetric theta series -/

/-- The defining series for `psi(q^2)` is absolutely summable on the chapter
disk.  It is the unilateral theta majorant with equal coefficient and base. -/
theorem psi_sq_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Chapter01.Entry_1_6_6.psiTerm (q ^ 2)) := by
  have hq2 := Chapter01.Heine.norm_sq_lt_one q hq
  have hs := summable_thetaNatTerm (q ^ 2) (q ^ 2) hq2
  exact hs.congr fun n => by
    unfold thetaNatTerm Chapter01.Entry_1_6_6.psiTerm
    rw [← pow_add, show n + Nat.choose n 2 =
        RNotesQseries.triangular n by
      rw [RNotesQseries.triangular,
        RNotes.forward_triangular_eq_choose_add]
      omega]

/-- A positive odd symmetric-theta term is `z` times the corresponding
triangular term of `psi(q^2)`. -/
theorem symmetricThetaTerm_odd_nat
    (q z : ℂ) (hz4 : z ^ 4 = q) (n : ℕ) :
    ramanujanThetaTerm z z ((2 * n + 1 : ℕ) : ℤ) =
      z * Chapter01.Entry_1_6_6.psiTerm (q ^ 2) n := by
  rw [Entry_2_3_2.symmetricThetaTerm_nat]
  unfold Chapter01.Entry_1_6_6.psiTerm
  have hsquare : (2 * n + 1) ^ 2 =
      1 + 8 * RNotesQseries.triangular n := by
    have htri := RNotesQseries.two_mul_triangular n
    nlinarith
  rw [hsquare,
    show 8 * RNotesQseries.triangular n =
      4 * (2 * RNotesQseries.triangular n) by omega,
    pow_add, pow_mul z 4, hz4, pow_mul q 2]
  simp

/-- The negative odd term paired with `2n+1` has the same value. -/
theorem symmetricThetaTerm_odd_neg
    (q z : ℂ) (hz4 : z ^ 4 = q) (n : ℕ) :
    ramanujanThetaTerm z z (-((2 * n + 1 : ℕ) : ℤ)) =
      z * Chapter01.Entry_1_6_6.psiTerm (q ^ 2) n := by
  rw [Entry_2_3_2.symmetricThetaTerm_neg]
  unfold Chapter01.Entry_1_6_6.psiTerm
  have hsquare : (2 * n + 1) ^ 2 =
      1 + 8 * RNotesQseries.triangular n := by
    have htri := RNotesQseries.two_mul_triangular n
    nlinarith
  rw [hsquare,
    show 8 * RNotesQseries.triangular n =
      4 * (2 * RNotesQseries.triangular n) by omega,
    pow_add, pow_mul z 4, hz4, pow_mul q 2]
  simp

/-- Reindexing the odd integers and pairing opposite signs turns their
symmetric-theta subseries into twice the defining `psi(q^2)` series. -/
theorem oddTheta_subseries_eq_psi
    (q z : ℂ) (hq : chapterDomain q) (hz4 : z ^ 4 = q) :
    (∑' n : ℤ, ramanujanThetaTerm z z (2 * n + 1)) =
      2 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  let g : ℤ → ℂ := fun n => ramanujanThetaTerm z z (2 * n + 1)
  have hpsi := psi_sq_summable q hq
  have hnat : Summable (fun n : ℕ => g (n : ℤ)) := by
    exact (hpsi.mul_left z).congr fun n => by
      dsimp [g]
      exact (symmetricThetaTerm_odd_nat q z hz4 n).symm
  have hneg : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) := by
    exact (hpsi.mul_left z).congr fun n => by
      change z * Chapter01.Entry_1_6_6.psiTerm (q ^ 2) n =
        ramanujanThetaTerm z z (2 * (-((n : ℤ) + 1)) + 1)
      have hindex : 2 * (-((n : ℤ) + 1)) + 1 =
          -((2 * n + 1 : ℕ) : ℤ) := by omega
      rw [hindex]
      exact (symmetricThetaTerm_odd_neg q z hz4 n).symm
  rw [show (∑' n : ℤ, ramanujanThetaTerm z z (2 * n + 1)) =
      ∑' n : ℤ, g n by rfl,
    tsum_of_nat_of_neg_add_one hnat hneg]
  have hnatSum : (∑' n : ℕ, g (n : ℤ)) =
      z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
    rw [Chapter01.Entry_1_6_6.psi, ← tsum_mul_left]
    exact tsum_congr fun n => symmetricThetaTerm_odd_nat q z hz4 n
  have hnegSum : (∑' n : ℕ, g (-((n : ℤ) + 1))) =
      z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
    rw [Chapter01.Entry_1_6_6.psi, ← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [g]
    have hindex : 2 * (-((n : ℤ) + 1)) + 1 =
        -((2 * n + 1 : ℕ) : ℤ) := by omega
    rw [hindex]
    exact symmetricThetaTerm_odd_neg q z hz4 n
  rw [hnatSum, hnegSum]
  ring

/-- Subtracting the symmetric theta series at opposite parameters projects
onto odd indices.  Direct reindexing evaluates that projection as
`4*z*psi(q^2)`; this is the odd half of source calculation (2.3.3). -/
theorem symmetricTheta_odd_projection
    (q z : ℂ) (hq : chapterDomain q) (hz4 : z ^ 4 = q)
    (hz : ‖z‖ < 1) :
    ramanujanTheta z z - ramanujanTheta (-z) (-z) =
      4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one z hz
  have hfirst : ThetaSummable z z := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [pow_two] using hz2
  have hsecond : ThetaSummable (-z) (-z) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show (-z) * (-z) = z ^ 2 by ring] using hz2
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm z z k - ramanujanThetaTerm (-z) (-z) k
  have hf : Summable f := hfirst.sub hsecond
  let oddSet : Set ℤ := {k | Odd k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl oddSet
  have hodd :
      (∑' k : oddSet, f k) =
        4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
    calc
      (∑' k : oddSet, f k) = ∑' n : ℤ, f (2 * n + 1) := by
        first | exact (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
              | (have hsimpa_aux := (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm; simp [oddSet] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta oddSet; simpa [oddSet] using (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm)
              | simpa [oddSet] using (Chapter01.Entry_1_7_6.oddIntEquiv.tsum_eq (fun k : oddSet => f k)).symm
      _ = ∑' n : ℤ, 2 * ramanujanThetaTerm z z (2 * n + 1) := by
        apply tsum_congr
        intro n
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_odd 1 z n
        simp only [mul_one] at hneg
        rw [hneg]
        ring
      _ = 2 * ∑' n : ℤ, ramanujanThetaTerm z z (2 * n + 1) := by
        rw [tsum_mul_left]
      _ = 4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
        rw [oddTheta_subseries_eq_psi q z hq hz4]
        ring
  have heven :
      (∑' k : {k : ℤ // k ∈ oddSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ oddSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotOdd : ¬Odd k := by simpa [oddSet] using hk
      rcases Int.even_or_odd k with ⟨n, hn⟩ | hodd'
      · have hkform : k = 2 * n := by omega
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_even 1 z n
        simp only [mul_one] at hneg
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
    (∑' n : ℤ, ramanujanThetaTerm z z n) -
          ∑' n : ℤ, ramanujanThetaTerm (-z) (-z) n =
        ∑' n : ℤ, f n := (hfirst.tsum_sub hsecond).symm
    _ = 4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := hsplit.symm

/-- Jacobi's two product evaluations and the odd theta projection evaluate
the difference of product squares produced by q-binomial parity. -/
theorem product_square_diff_eq_psi
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    qPochhammerInfinity r r *
        (qPochhammerInfinity (-z) r ^ 2 -
          qPochhammerInfinity z r ^ 2) =
      4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  have hr0 : r ≠ 0 := by
    intro hzero
    apply hq0
    simpa [hzero] using hr.symm
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hr0
    simpa [hzero] using hz.symm
  have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr
  have hznorm := Entry_2_3_2.root_norm_lt_one r z hrnorm hz
  have hz4 : z ^ 4 = q := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz, hr]
  have hprojection := symmetricTheta_odd_projection q z hq hz4 hznorm
  have hproducts := Entry_2_3_2.symmetricTheta_product_pair
    r z hz hz0 hrnorm
  calc
    qPochhammerInfinity r r *
          (qPochhammerInfinity (-z) r ^ 2 -
            qPochhammerInfinity z r ^ 2) =
        ramanujanTheta z z - ramanujanTheta (-z) (-z) := by
      rw [hproducts.1, hproducts.2]
      ring
    _ = 4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := hprojection

/-! ## Sears bridge and elimination of the auxiliary roots -/

/-- The exact source specialization of limiting Sears--Thomae, normalized
so that both sides are free of the removable factors `1-r` and `1-q`. -/
theorem searsBridge
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    2 * z * qPochhammerInfinity (-r) q * leftSeries q =
      qPochhammerInfinity r q * oddBinomialSeries r z := by
  have hr0 : r ≠ 0 := by
    intro hzero
    apply hq0
    simpa [hzero] using hr.symm
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hr0
    simpa [hzero] using hz.symm
  have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr
  have hqrnorm : ‖q * r‖ < 1 := by
    rw [norm_mul]
    have hpos : 0 < (1 - ‖q‖) * (1 - ‖r‖) :=
      mul_pos (sub_pos.mpr hq) (sub_pos.mpr hrnorm)
    nlinarith [norm_nonneg q, norm_nonneg r]
  have hD : DenominatorAdmissible (q * r) q := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q * r) q hqrnorm hq n
  have hE : DenominatorAdmissible (-(q * r)) q := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-(q * r)) q (by simpa using hqrnorm) hq n
  have hEA : -(q * r) / (-q) = r := by
    field_simp [hq0]
  have hsears := limitingSearsThomae_crossMultiplied
    (-q) (-q) (q * r) (-(q * r)) q hq hq0
    (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0)
    (mul_ne_zero hq0 hr0) (neg_ne_zero.mpr (mul_ne_zero hq0 hr0))
    (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) (by rw [hEA]; exact hrnorm) hD hE
  rw [hEA] at hsears
  have hleft := limitingLeft_eq_scaled_leftSeries q r hr hq
  have hright :=
    two_z_mul_limitingRight_eq_oddBinomialSeries q r z hr hz hq
  have hnegShift :
      qPochhammerInfinity (-r) q =
        (1 + r) * qPochhammerInfinity (-(q * r)) q := by
    have hsplit := qPochhammerInfinity_eq_finite_mul_shift (-r) q hq 1
    simpa [show -r * q = -(q * r) by ring] using hsplit
  have hfactor : 1 - q = (1 - r) * (1 + r) := by
    rw [← hr]
    ring
  have h1r : 1 - r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : ‖r‖ = 1 := by rw [← h]; norm_num
    linarith
  apply mul_left_cancel₀ h1r
  calc
    (1 - r) *
          (2 * z * qPochhammerInfinity (-r) q * leftSeries q) =
        2 * z *
          (qPochhammerInfinity (-(q * r)) q *
            ((1 - q) * leftSeries q)) := by
      rw [hnegShift, hfactor]
      ring
    _ = 2 * z *
          (qPochhammerInfinity (-(q * r)) q *
            limitingLeft (-q) (-q) (q * r) (-(q * r)) q) := by
      rw [hleft]
    _ = 2 * z *
          (qPochhammerInfinity r q *
            limitingRight (-q) (-q) (q * r) (-(q * r)) q) := by
      rw [hsears]
    _ = qPochhammerInfinity r q *
          ((1 - r) * oddBinomialSeries r z) := by
      rw [← hright]
      ring
    _ = (1 - r) *
          (qPochhammerInfinity r q * oddBinomialSeries r z) := by ring

/-- Combining Sears with the two odd projections yields the desired identity
before cancelling the nonzero algebraic root. -/
theorem four_z_phi_mul_leftSeries
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    4 * z * (Chapter01.Entry_1_4_9.phiNeg q * leftSeries q) =
      4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr
  have hznorm := Entry_2_3_2.root_norm_lt_one r z hrnorm hz
  have hsears := searsBridge q r z hq hr hz hq0
  have hbinomial := oddBinomial_product_cross r z hrnorm hznorm
  have hhalf := Entry_2_3_2.infinite_half_base_pair
    q r z hr hz hrnorm
  have htheta := product_square_diff_eq_psi q r z hq hr hz hq0
  have hroot := Entry_2_3_2.rootProduct_eq_phiNeg q r hq hr
  calc
    4 * z * (Chapter01.Entry_1_4_9.phiNeg q * leftSeries q) =
        2 * qPochhammerInfinity r r *
          (2 * z * qPochhammerInfinity (-r) q * leftSeries q) := by
      rw [← hroot]
      ring
    _ = 2 * qPochhammerInfinity r r *
          (qPochhammerInfinity r q * oddBinomialSeries r z) := by
      rw [hsears]
    _ = qPochhammerInfinity r r *
          (2 * qPochhammerInfinity z r *
            qPochhammerInfinity (-z) r * oddBinomialSeries r z) := by
      rw [← hhalf]
      ring
    _ = qPochhammerInfinity r r *
          (qPochhammerInfinity (-z) r ^ 2 -
            qPochhammerInfinity z r ^ 2) := by rw [hbinomial]
    _ = 4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := htheta

/-- Denominator-cleared Entry 2.3.3 away from the regular zero endpoint. -/
theorem crossMultipliedIdentity_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_4_9.phiNeg q * leftSeries q =
      Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr' : r ^ 2 = q := by simpa using hr
  rcases IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2) with ⟨z, hz⟩
  have hz' : z ^ 2 = r := by simpa using hz
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hq0
    rw [← hr', ← hz', hzero]
    norm_num
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hz0)
  exact four_z_phi_mul_leftSeries q r z hq hr' hz' hq0

/-! ## Endpoint, convergence, and the literal source theorem -/

@[simp] theorem leftTerm_zero_succ (n : ℕ) : leftTerm 0 (n + 1) = 0 := by
  unfold leftTerm
  have htri : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  rw [zero_pow htri]
  ring

@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_zero_succ n

/-- The source series is absolutely summable on the complete chapter disk. -/
theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_zero_succ n
  · rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
    have hr' : r ^ 2 = q := by simpa using hr
    have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr'
    have hqrnorm : ‖q * r‖ < 1 := by
      rw [norm_mul]
      have hpos : 0 < (1 - ‖q‖) * (1 - ‖r‖) :=
        mul_pos (sub_pos.mpr hq) (sub_pos.mpr hrnorm)
      nlinarith [norm_nonneg q, norm_nonneg r]
    have hD : DenominatorAdmissible (q * r) q := by
      intro n
      exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (q * r) q hqrnorm hq n
    have hE : DenominatorAdmissible (-(q * r)) q := by
      intro n
      exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (-(q * r)) q (by simpa using hqrnorm) hq n
    have hs := limitingLeft_summable
      (-q) (-q) (q * r) (-(q * r)) q hq hD hE
    have hscaled : Summable (fun n : ℕ => (1 - q) * leftTerm q n) :=
      hs.congr fun n => limitingLeftTerm_eq_scaled_leftTerm q r hr' hq n
    have h1q : 1 - q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      rw [← h] at hq
      norm_num [chapterDomain] at hq
    exact (summable_mul_left_iff h1q).mp hscaled

/-- Entry 2.3.3 in denominator-cleared form, including `q=0`. -/
theorem crossMultipliedIdentity (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg q * leftSeries q =
      Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0
      (by norm_num [Chapter01.Entry_1_6_6.chapterDomain])
    rw [leftSeries_zero]
    simpa [Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero] using hpsi.symm
  · exact crossMultipliedIdentity_of_ne_zero q hq hq0

/-- Source-fidelity certificate: the printed Sears specialization, the odd
q-binomial projection, and the odd bilateral-theta projection are all exposed
with algebraic roots and no fractional powers. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ∃ r z : ℂ, r ^ 2 = q ∧ z ^ 2 = r ∧
      2 * z * qPochhammerInfinity (-r) q * leftSeries q =
        qPochhammerInfinity r q * oddBinomialSeries r z ∧
      qBinomialSeries (-1) r z - qBinomialSeries (-1) r (-z) =
        2 * oddBinomialSeries r z ∧
      ramanujanTheta z z - ramanujanTheta (-z) (-z) =
        4 * z * Chapter01.Entry_1_6_6.psi (q ^ 2) := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr' : r ^ 2 = q := by simpa using hr
  rcases IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2) with ⟨z, hz⟩
  have hz' : z ^ 2 = r := by simpa using hz
  have hrnorm := Entry_2_3_2.root_norm_lt_one q r hq hr'
  have hznorm := Entry_2_3_2.root_norm_lt_one r z hrnorm hz'
  have hz4 : z ^ 4 = q := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz', hr']
  exact ⟨r, z, hr', hz', searsBridge q r z hq hr' hz' hq0,
    qBinomial_odd_projection r z hrnorm hznorm,
    symmetricTheta_odd_projection q z hq hz4 hznorm⟩

/-- Entry 2.3.3 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hphi := (sourceDenominators q hq).2.2
  rw [statement]
  exact (eq_div_iff hphi).2 (by
    simpa [mul_comm] using crossMultipliedIdentity q hq)

end RNotes.PartII.Chapter02.Entry_2_3_3


