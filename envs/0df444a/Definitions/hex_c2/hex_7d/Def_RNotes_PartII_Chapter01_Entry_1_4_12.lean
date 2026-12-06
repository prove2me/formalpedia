-- Prove2me | Definitions.hex_c2.hex_7d.Def_RNotes_PartII_Chapter01_Entry_1_4_12
-- name    : RNotes_PartII_Chapter01_Entry_1_4_12
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:42:19.284506+00:00
-- url     : https://prove2.me/theorems/c27d737a-8046-4221-8b0a-9234e6683143
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_12
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_12` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_12 of the rnote repository at 163a232e.

import Definitions.hex_f2.hex_40.Def_RNotes_PartII_Chapter01_Entry_1_4_11

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.12

Andrews--Berndt, Part II, Entry 1.4.12, formula (1.4.20), begins on printed
page 19 and is proved on printed page 20 (full-book PDF pages 30--31).  Under
the chapter convention `‖q‖ < 1`, it states that, for `‖a‖, ‖b‖ < 1` and a
positive integer `h`,

`(-b*q^h;q^h)_infinity *
    sum m, a^m*q^(m*(m+1)/2) / ((q;q)_m*(-b*q^h;q^h)_m)`

equals

`(-a*q;q)_infinity *
    sum m, b^m*q^(h*m*(m+1)/2) / ((q^h;q^h)_m*(-a*q;q)_(h*m))`.

The book obtains the identity from Theorem 1.2.1 by two limiting
specializations.  The formal proof below uses the elementary structure hidden
by those limits.  Split either outside product after the finite prefix in its
summand and expand the remaining tail with Euler's series.  Both sides become
the same absolutely summable double series, with its two indices interchanged.
Thus Lean verifies the printed identity by an explicitly recorded alternative
proof; it does not certify the book's limiting derivation.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_12

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter condition together with the two bounds printed in the entry. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.12. -/
noncomputable def leftTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  a ^ m * q ^ RNotesQseries.triangular m /
    (RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch (-b * q ^ h) (q ^ h) m)

/-- The series on the left side. -/
noncomputable def leftSeries (a b q : ℂ) (h : ℕ) : ℂ :=
  ∑' m : ℕ, leftTerm a b q h m

/-- The summand on the right side of Entry 1.4.12. -/
noncomputable def rightTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  b ^ m * (q ^ h) ^ RNotesQseries.triangular m /
    (RNotes.Upstream.finiteQPoch (q ^ h) (q ^ h) m *
      RNotes.Upstream.finiteQPoch (-a * q) q (h * m))

/-- The series on the right side. -/
noncomputable def rightSeries (a b q : ℂ) (h : ℕ) : ℂ :=
  ∑' m : ℕ, rightTerm a b q h m

/-- Entry 1.4.12 exactly as printed, with the positive integer named `h` to
avoid collision with series indices. -/
noncomputable def statement (a b q : ℂ) (h : ℕ) : Prop :=
  qPochhammerInfinity (-b * q ^ h) (q ^ h) * leftSeries a b q h =
    qPochhammerInfinity (-a * q) q * rightSeries a b q h

/-! ## Domain consequences -/

/-- A positive power of the chapter base remains inside the open unit disk. -/
theorem poweredBase_norm_lt_one (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    ‖q ^ h‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hsource.1 (Nat.ne_of_gt hh)

/-- The finite parameter on the left lies inside the open unit disk. -/
theorem leftParameter_norm_lt_one (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    ‖-b * q ^ h‖ < 1 := by
  rw [norm_mul, norm_neg]
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  calc
    ‖b‖ * ‖q ^ h‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hQ.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- The finite parameter on the right lies inside the open unit disk. -/
theorem rightParameter_norm_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖-a * q‖ < 1 := by
  rw [norm_mul, norm_neg]
  calc
    ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2.1

/-- Every finite q-Pochhammer denominator in the printed identity is
nonzero on the source domain. -/
theorem sourceDenominators (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch q q m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (-b * q ^ h) (q ^ h) m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (q ^ h) (q ^ h) m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (-a * q) q m ≠ 0) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  exact ⟨finiteEulerPochhammer_ne_zero q hsource.1,
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-b * q ^ h) (q ^ h)
      (leftParameter_norm_lt_one a b q h hsource hh) hQ,
    finiteEulerPochhammer_ne_zero (q ^ h) hQ,
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-a * q) q (rightParameter_norm_lt_one a b q hsource) hsource.1⟩

/-! ## The common double series -/

/-- The common kernel exposed by expanding either shifted product tail. -/
noncomputable def doubleTerm (a b q : ℂ) (h r s : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q a r *
    Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
      (q ^ h) ^ (r * s)

/-- A row is Euler's series with parameter `b*(q^h)^r`. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (h r s : ℕ) :
    doubleTerm a b q h r s =
      Entry_1_4_6.eulerParameterTerm q a r *
        Entry_1_4_6.eulerParameterTerm
          (q ^ h) (b * (q ^ h) ^ r) s := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is Euler's series with parameter `a*(q^h)^s`. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (h r s : ℕ) :
    doubleTerm a b q h r s =
      Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
        Entry_1_4_6.eulerParameterTerm q (a * (q ^ h) ^ s) r := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (Function.uncurry (doubleTerm a b q h)) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  have hA := Entry_1_4_8.eulerParameterSeries_summable q a hsource.1
  have hB :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ h) b hQ
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm q a p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b p.2‖) :=
    hA.norm.mul_of_nonneg hB.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨r, s⟩
  have hcross : ‖q ^ h‖ ^ (r * s) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ h)) hQ.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖ *
          ‖q ^ h‖ ^ (r * s) ≤
        (‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates a row. -/
theorem row_eq (a b q : ℂ) (h r : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    (∑' s : ℕ, doubleTerm a b q h r s) =
      Entry_1_4_6.eulerParameterTerm q a r *
        qPochhammerInfinity (-(b * (q ^ h) ^ r) * (q ^ h)) (q ^ h) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  calc
    (∑' s : ℕ, doubleTerm a b q h r s) =
        ∑' s : ℕ,
          Entry_1_4_6.eulerParameterTerm q a r *
            Entry_1_4_6.eulerParameterTerm
              (q ^ h) (b * (q ^ h) ^ r) s :=
      tsum_congr (doubleTerm_eq_rowTerm a b q h r)
    _ = Entry_1_4_6.eulerParameterTerm q a r *
          Entry_1_4_6.eulerParameterSeries
            (q ^ h) (b * (q ^ h) ^ r) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q a r *
          qPochhammerInfinity (-(b * (q ^ h) ^ r) * (q ^ h)) (q ^ h) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ h) (b * (q ^ h) ^ r) hQ]

/-- The outside product times one left summand is one row. -/
theorem leftProductTerm_eq_row (a b q : ℂ) (h r : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    qPochhammerInfinity (-b * q ^ h) (q ^ h) *
        leftTerm a b q h r =
      ∑' s : ℕ, doubleTerm a b q h r s := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-b * q ^ h) (q ^ h) hQ r
  have hshift :
      (-b * q ^ h) * (q ^ h) ^ r =
        -(b * (q ^ h) ^ r) * (q ^ h) := by ring
  rw [hshift] at hsplit
  have hdens := sourceDenominators a b q h hsource hh
  have hleftDen :
      RNotes.Upstream.finiteQPoch (-(b * q ^ h)) (q ^ h) r ≠ 0 := by
    simpa [neg_mul] using hdens.2.1 r
  rw [row_eq a b q h r hsource hh, hsplit]
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  field_simp [hdens.1 r, hleftDen]

/-- Euler's product formula evaluates a column. -/
theorem column_eq (a b q : ℂ) (h s : ℕ)
    (hsource : sourceDomain a b q) :
    (∑' r : ℕ, doubleTerm a b q h r s) =
      Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
        qPochhammerInfinity (-(a * (q ^ h) ^ s) * q) q := by
  calc
    (∑' r : ℕ, doubleTerm a b q h r s) =
        ∑' r : ℕ,
          Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
            Entry_1_4_6.eulerParameterTerm q (a * (q ^ h) ^ s) r :=
      tsum_congr fun r => doubleTerm_eq_columnTerm a b q h r s
    _ = Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
          Entry_1_4_6.eulerParameterSeries q (a * (q ^ h) ^ s) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
          qPochhammerInfinity (-(a * (q ^ h) ^ s) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (a * (q ^ h) ^ s) hsource.1]

/-- The outside product times one right summand is one column. -/
theorem rightProductTerm_eq_column (a b q : ℂ) (h s : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    qPochhammerInfinity (-a * q) q * rightTerm a b q h s =
      ∑' r : ℕ, doubleTerm a b q h r s := by
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-a * q) q hsource.1 (h * s)
  have hpower : (q ^ h) ^ s = q ^ (h * s) := by rw [← pow_mul]
  have hshift :
      (-a * q) * q ^ (h * s) = -(a * (q ^ h) ^ s) * q := by
    rw [hpower]
    ring
  rw [hshift] at hsplit
  have hdens := sourceDenominators a b q h hsource hh
  have hrightDen :
      RNotes.Upstream.finiteQPoch (-(a * q)) q (h * s) ≠ 0 := by
    simpa [neg_mul] using hdens.2.2.2 (h * s)
  rw [column_eq a b q h s hsource, hsplit]
  unfold rightTerm Entry_1_4_6.eulerParameterTerm
  field_simp [hdens.2.2.1 s, hrightDen]

/-! ## Convergence and the source identity -/

/-- The printed left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (leftTerm a b q h) := by
  have hrows := (doubleTerm_summable a b q h hsource hh).prod
  have hscaled :
      Summable (fun r : ℕ =>
        qPochhammerInfinity (-b * q ^ h) (q ^ h) *
          leftTerm a b q h r) :=
    hrows.congr fun r => (leftProductTerm_eq_row a b q h r hsource hh).symm
  have hproduct : qPochhammerInfinity (-b * q ^ h) (q ^ h) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b * q ^ h) (q ^ h)
      (leftParameter_norm_lt_one a b q h hsource hh)
      (poweredBase_norm_lt_one a b q h hsource hh)
  exact (summable_mul_left_iff hproduct).mp hscaled

/-- The printed right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (rightTerm a b q h) := by
  have hcolumns :=
    (doubleTerm_summable a b q h hsource hh).prod_symm.prod
  have hscaled :
      Summable (fun s : ℕ =>
        qPochhammerInfinity (-a * q) q * rightTerm a b q h s) :=
    hcolumns.congr fun s =>
      (rightProductTerm_eq_column a b q h s hsource hh).symm
  have hproduct : qPochhammerInfinity (-a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-a * q) q (rightParameter_norm_lt_one a b q hsource) hsource.1
  exact (summable_mul_left_iff hproduct).mp hscaled

/-- Both printed sides are evaluations of the same absolutely summable
double series.  This records how the formal proof relates to the source. -/
theorem relationToSource (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    (qPochhammerInfinity (-b * q ^ h) (q ^ h) * leftSeries a b q h =
        ∑' r : ℕ, ∑' s : ℕ, doubleTerm a b q h r s) ∧
      (qPochhammerInfinity (-a * q) q * rightSeries a b q h =
        ∑' r : ℕ, ∑' s : ℕ, doubleTerm a b q h r s) := by
  have hdouble := doubleTerm_summable a b q h hsource hh
  constructor
  · rw [leftSeries, ← tsum_mul_left]
    exact tsum_congr fun r => leftProductTerm_eq_row a b q h r hsource hh
  · rw [rightSeries, ← tsum_mul_left]
    calc
      (∑' s : ℕ,
          qPochhammerInfinity (-a * q) q * rightTerm a b q h s) =
          ∑' s : ℕ, ∑' r : ℕ, doubleTerm a b q h r s :=
        tsum_congr fun s => rightProductTerm_eq_column a b q h s hsource hh
      _ = ∑' r : ℕ, ∑' s : ℕ, doubleTerm a b q h r s :=
        hdouble.tsum_comm

/-- Entry 1.4.12 on the printed domain. -/
theorem identity (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    statement a b q h := by
  have hcommon := relationToSource a b q h hsource hh
  rw [statement]
  exact hcommon.1.trans hcommon.2.symm

end RNotes.PartII.Chapter01.Entry_1_4_12


