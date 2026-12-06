-- Prove2me | Definitions.hex_4f.hex_56.Def_RNotes_PartII_Chapter03_Entry_3_6_3
-- name    : RNotes_PartII_Chapter03_Entry_3_6_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:21:01.783125+00:00
-- url     : https://prove2.me/theorems/4f560a86-4635-52d8-ae7b-aaf28f54e7b4
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_6_3
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_6_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 130 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_6_3 of the rnote repository at 10f18208.

import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
import Definitions.hex_73.hex_c4.Def_RNotes_PartII_Chapter03_Entry_3_3_3
import Definitions.hex_08.hex_a9.Def_RNotes_PartII_Chapter03_Entry_3_6_1
import Definitions.hex_d6.hex_f2.Def_RNotes_PartII_Chapter03_Entry_3_6_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.6.3

Andrews--Berndt, Part II, Entry 3.6.3, printed page 76, records a
bilateral-product identity involving `q^(1/4)` and `q^(1/2)`.  We choose one
algebraic fourth root `r`, put `q=r^4`, and interpret the square root as
`r^2`.  This coordination is required by the source proof.

The printed hypothesis only excludes `a=0`.  It does not exclude `b=0`, even
though two finite q-Pochhammer parameters contain `1/b`, and it does not
exclude zeros of the finite denominator families `(b*q;q)_n` and
`(b*r^2;q)_n`.  The corrected right side below replaces the reciprocal
parameters by homogeneous finite products and the product-denominator pairs
by shifted infinite tails.  It is meaningful for every `b`.  The literal
printed formula is recovered separately on its ordinary regular locus.

The proof follows the source.  The four unilateral lanes form one bilateral
shifted-tail series.  Euler expansion gives an absolutely summable
`Int × Nat` kernel; the affine change `(N,m) -> (N+m,m)` separates it into
the product of the source theta series and the unilateral Euler series.
The endpoint `r=0` is evaluated directly because the bilateral shifted-tail
intermediate contains negative powers of `r`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_3

open RNotes
open Filter
open scoped Topology

/-- The source base expressed through one coherent fourth root. -/
noncomputable def base (r : ℂ) : ℂ := r ^ 4

/-- The Chapter 3 disk condition in the chosen-root coordinate. -/
def chapterDomain (r : ℂ) : Prop :=
  ‖r‖ < 1

/-- The local hypothesis printed with Entry 3.6.3. -/
def printedDomain (a r : ℂ) : Prop :=
  chapterDomain r ∧ a ≠ 0

/-- Ordinary regularity of every quotient occurring in the printed right
side. -/
def LiteralRegular (b r : ℂ) : Prop :=
  b ≠ 0 ∧
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch (b * base r) (base r) n ≠ 0) ∧
    (∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n ≠ 0)

/-! ## Source left side -/

/-- The bilateral theta summand `a^k q^(k^2/4)`. -/
noncomputable def sourceThetaTerm (r a : ℂ) (k : ℤ) : ℂ :=
  Entry_3_3_3.FTerm r a k

noncomputable def sourceThetaSeries (r a : ℂ) : ℂ :=
  ∑' k : ℤ, sourceThetaTerm r a k

/-- The unilateral Euler summand on the source left side. -/
noncomputable def sourceEulerTerm (r a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * b ^ n * r ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (base r) (base r) n

noncomputable def sourceEulerSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceEulerTerm r a b n

noncomputable def sourceLeft (r a b : ℂ) : ℂ :=
  sourceThetaSeries r a * sourceEulerSeries r a b

/-! ## Bilateral Euler kernel -/

/-- The bilateral series obtained by joining the four source lanes before
Euler expansion. -/
noncomputable def shiftedTailTerm (r a b : ℂ) (N : ℤ) : ℂ :=
  a ^ (-N) * r ^ (N ^ 2) *
    qPochhammerInfinity
      (b * r ^ (2 * (N + 1))) (base r)

/-- The reflected theta factor produced by the affine Euler reindexing. -/
noncomputable def reflectedThetaTerm (r a : ℂ) (J : ℤ) : ℂ :=
  a ^ (-J) * r ^ (J ^ 2)

/-- Euler expansion of one bilateral shifted tail. -/
noncomputable def rawDoubleTerm (r a b : ℂ) (p : ℤ × ℕ) : ℂ :=
  a ^ (-p.1) * r ^ (p.1 ^ 2) *
    PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
      (base r) (-b * r ^ (2 * p.1 - 2)) p.2

/-- The kernel after `(N,m) -> (N+m,m)`, with separated coordinates. -/
noncomputable def separatedTerm (r a b : ℂ) (p : ℤ × ℕ) : ℂ :=
  reflectedThetaTerm r a p.1 * sourceEulerTerm r a b p.2

/-! ## Literal printed right side -/

/-- The odd nonnegative lane inside the first printed bracket. -/
noncomputable def literalOddPositiveTerm (r a b : ℂ) (n : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2 + n) /
    RNotes.Upstream.finiteQPoch (b * base r) (base r) n

/-- The odd negative lane, with the printed index shifted from `n>=1` to
`k>=0`. -/
noncomputable def literalOddNegativeTerm (r a b : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) * a ^ (2 * (k + 1)) * b ^ (k + 1) *
      (base r) ^ RNotesQseries.triangular k *
    RNotes.Upstream.finiteQPoch (1 / b) (base r) (k + 1)

/-- The even positive lane, with the printed index shifted from `n>=1`. -/
noncomputable def literalEvenPositiveTerm (r a b : ℂ) (k : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * (k + 1)) * (base r) ^ ((k + 1) ^ 2) /
    RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) (k + 1)

/-- The even nonpositive lane in the second printed bracket. -/
noncomputable def literalEvenNegativeTerm (r a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * b ^ n * r ^ (2 * n ^ 2) *
    RNotes.Upstream.finiteQPoch (r ^ 2 / b) (base r) n

noncomputable def literalOddPositiveSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, literalOddPositiveTerm r a b n

noncomputable def literalOddNegativeSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, literalOddNegativeTerm r a b n

noncomputable def literalEvenPositiveSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, literalEvenPositiveTerm r a b n

noncomputable def literalEvenNegativeSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, literalEvenNegativeTerm r a b n

/-- Entry 3.6.3 exactly as printed after choosing `q^(1/4)=r` and shifting
the two sums which start at one. -/
noncomputable def literalRight (r a b : ℂ) : ℂ :=
  qPochhammerInfinity (b * base r) (base r) *
      (a⁻¹ * r *
        (literalOddPositiveSeries r a b + literalOddNegativeSeries r a b)) +
    qPochhammerInfinity (b * r ^ 2) (base r) *
      (literalEvenPositiveSeries r a b + literalEvenNegativeSeries r a b)

noncomputable def literalStatement (r a b : ℂ) : Prop :=
  sourceLeft r a b = literalRight r a b

/-! ## Denominator-free continuation -/

/-- The odd positive source contribution after cancelling its finite prefix
against the outside infinite product. -/
noncomputable def oddPositiveTerm (r a b : ℂ) (n : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * n + 1) * r ^ ((2 * n + 1) ^ 2) *
    qPochhammerInfinity
      (b * base r * (base r) ^ n) (base r)

/-- The homogeneous odd negative contribution. -/
noncomputable def oddNegativeTerm (r a b : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) * a ^ (2 * k + 1) * r *
      (base r) ^ RNotesQseries.triangular k *
      PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        b (-1) (base r) (k + 1)

/-- The even positive contribution after finite-prefix cancellation. -/
noncomputable def evenPositiveTerm (r a b : ℂ) (k : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * (k + 1)) * (base r) ^ ((k + 1) ^ 2) *
    qPochhammerInfinity
      (b * r ^ 2 * (base r) ^ (k + 1)) (base r)

/-- The homogeneous even nonpositive contribution. -/
noncomputable def evenNegativeTerm (r a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * r ^ (2 * n ^ 2) *
    PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
      b (-(r ^ 2)) (base r) n

noncomputable def oddPositiveSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, oddPositiveTerm r a b n

noncomputable def oddNegativeSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, oddNegativeTerm r a b n

noncomputable def evenPositiveSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, evenPositiveTerm r a b n

noncomputable def evenNegativeSeries (r a b : ℂ) : ℂ :=
  ∑' n : ℕ, evenNegativeTerm r a b n

/-- The continued right side is defined for every `b`, including every
removable finite-prefix zero. -/
noncomputable def correctedRight (r a b : ℂ) : ℂ :=
  oddPositiveSeries r a b +
      qPochhammerInfinity (b * base r) (base r) *
        oddNegativeSeries r a b +
    evenPositiveSeries r a b +
      qPochhammerInfinity (b * r ^ 2) (base r) *
        evenNegativeSeries r a b

noncomputable def correctedStatement (r a b : ℂ) : Prop :=
  sourceLeft r a b = correctedRight r a b

/-! ## Source-domain and elementary parameter certificates -/

/-- The printed assumptions allow `b=0`, where the two reciprocal upper
parameters have no ordinary complex meaning. -/
theorem printedDomain_not_literalRegular :
    ∃ a b r : ℂ, printedDomain a r ∧ ¬ LiteralRegular b r := by
  refine ⟨1, 0, (1 / 2 : ℂ), ?_, ?_⟩
  · constructor
    · norm_num [chapterDomain, Complex.norm_real]
    · norm_num
  · intro h
    exact h.1 rfl

/-- The printed hypotheses allow both an undefined reciprocal parameter and
a nonzero `b` at which a finite denominator vanishes. -/
theorem printedDomainFailures :
    (∃ r a b : ℂ,
      printedDomain a r ∧ b = 0 ∧ ¬ LiteralRegular b r) ∧
    (∃ r a b : ℂ,
      printedDomain a r ∧ b ≠ 0 ∧ ¬ LiteralRegular b r) := by
  constructor
  · refine ⟨(1 / 2 : ℂ), 1, 0, ?_, rfl, ?_⟩
    · norm_num [printedDomain, chapterDomain, Complex.norm_real]
    · intro hreg
      exact hreg.1 rfl
  · refine ⟨(1 / 2 : ℂ), 1, 16, ?_, by norm_num, ?_⟩
    · norm_num [printedDomain, chapterDomain, Complex.norm_real]
    · intro hreg
      have hbad := hreg.2.1 1
      norm_num [base, RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_zero] at hbad

/-- The first reciprocal finite product has the stated homogeneous
continuation. -/
theorem oddParameterPolynomial (b Q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (1 / b) Q n * b ^ n =
      PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-1) Q n := by
  simpa using
    (PartII.Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (-1) Q hb n)

/-- The second reciprocal finite product has the stated homogeneous
continuation. -/
theorem evenParameterPolynomial (b r Q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (r ^ 2 / b) Q n * b ^ n =
      PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        b (-(r ^ 2)) Q n := by
  simpa using
    (PartII.Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (-(r ^ 2)) Q hb n)

private theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

private theorem zpow_neg_nat_eq_inv_pow (z : ℂ) (n : ℕ) :
    z ^ (-(n : ℤ)) = z⁻¹ ^ n := by
  simp [zpow_neg, zpow_natCast, inv_pow]

private theorem zpow_one_sub_nat (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    Q ^ (1 - (n : ℤ)) = Q * Q⁻¹ ^ n := by
  rw [show 1 - (n : ℤ) = (1 : ℤ) + (-(n : ℤ)) by ring,
    zpow_add₀ hQ, zpow_neg_nat_eq_inv_pow Q n]
  simp

private theorem scaledFinitePoch_smul (c a d q : ℂ) (n : ℕ) :
    PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        (c * a) (c * d) q n =
      c ^ n *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch a d q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [PartII.Chapter01.Entry_1_3_2.scaledFinitePoch_succ
          (c * a) (c * d) q n,
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch_succ a d q n,
        ih, pow_succ c n]
      ring

private theorem finiteQPoch_reverse_scaled_inv
    (b Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * Q * Q⁻¹ ^ n) Q n =
      (-1 : ℂ) ^ n * Q⁻¹ ^ Nat.choose n 2 *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-1) Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hshift :
          (b * Q * Q⁻¹ ^ (n + 1)) * Q = b * Q * Q⁻¹ ^ n := by
        rw [pow_succ (Q⁻¹) n]
        calc
          (b * Q * (Q⁻¹ ^ n * Q⁻¹)) * Q =
              b * Q * Q⁻¹ ^ n * (Q⁻¹ * Q) := by ring
          _ = b * Q * Q⁻¹ ^ n := by
            rw [inv_mul_cancel₀ hQ]
            ring
      have hrec :
          RNotes.Upstream.finiteQPoch
              (b * Q * Q⁻¹ ^ (n + 1)) Q (n + 1) =
            (1 - b * Q * Q⁻¹ ^ (n + 1)) *
              RNotes.Upstream.finiteQPoch (b * Q * Q⁻¹ ^ n) Q n := by
        have hs := finiteQPoch_parameter_shift
          (b * Q * Q⁻¹ ^ (n + 1)) Q n
        rw [hshift] at hs
        rw [RNotes.Upstream.finiteQPoch_succ]
        calc
          RNotes.Upstream.finiteQPoch
                (b * Q * Q⁻¹ ^ (n + 1)) Q n *
              (1 - (b * Q * Q⁻¹ ^ (n + 1)) * Q ^ n) =
            (1 - (b * Q * Q⁻¹ ^ (n + 1)) * Q ^ n) *
              RNotes.Upstream.finiteQPoch
                (b * Q * Q⁻¹ ^ (n + 1)) Q n := by ring
          _ = (1 - b * Q * Q⁻¹ ^ (n + 1)) *
              RNotes.Upstream.finiteQPoch (b * Q * Q⁻¹ ^ n) Q n :=
            hs.symm
      have hparam :
          b * Q * Q⁻¹ ^ (n + 1) = b * Q⁻¹ ^ n := by
        rw [pow_succ (Q⁻¹) n]
        calc
          b * Q * (Q⁻¹ ^ n * Q⁻¹) =
              b * Q⁻¹ ^ n * (Q * Q⁻¹) := by ring
          _ = b * Q⁻¹ ^ n := by
            rw [mul_inv_cancel₀ hQ]
            ring
      have hcancel : Q⁻¹ ^ n * Q ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hQ, one_pow]
      have hfactor :
          1 - b * Q * Q⁻¹ ^ (n + 1) =
            (-1 : ℂ) * Q⁻¹ ^ n * (b + (-1 : ℂ) * Q ^ n) := by
        rw [hparam]
        calc
          1 - b * Q⁻¹ ^ n = Q⁻¹ ^ n * Q ^ n - b * Q⁻¹ ^ n := by
            rw [hcancel]
          _ = (-1 : ℂ) * Q⁻¹ ^ n *
              (b + (-1 : ℂ) * Q ^ n) := by ring
      rw [hrec, ih, hfactor,
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch_succ b (-1) Q n,
        choose_two_succ n, pow_succ (-1 : ℂ) n,
        pow_add (Q⁻¹) (Nat.choose n 2) n]
      ring

theorem finiteQPoch_reverse_scaled_all_b
    (b Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * Q ^ (1 - (n : ℤ))) Q n =
      (-1 : ℂ) ^ n * Q ^ (-(Nat.choose n 2 : ℤ)) *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-1) Q n := by
  rw [zpow_one_sub_nat Q hQ n,
    zpow_neg_nat_eq_inv_pow Q (Nat.choose n 2)]
  simpa only [mul_assoc] using
    finiteQPoch_reverse_scaled_inv b Q hQ n

private theorem scaledFinitePoch_rescale_r
    (b r Q : ℂ) (hr : r ≠ 0) (n : ℕ) :
    PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        (b * r⁻¹ ^ 2) (-1) Q n =
      r⁻¹ ^ (2 * n) *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-(r ^ 2)) Q n := by
  have hcancel : r⁻¹ ^ 2 * r ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  have hminus : r⁻¹ ^ 2 * (-(r ^ 2)) = (-1 : ℂ) := by
    calc
      r⁻¹ ^ 2 * (-(r ^ 2)) = -(r⁻¹ ^ 2 * r ^ 2) := by ring
      _ = (-1 : ℂ) := by rw [hcancel]
  have hsmul := scaledFinitePoch_smul
    (r⁻¹ ^ 2) b (-(r ^ 2)) Q n
  rw [hminus, ← pow_mul, mul_comm (r⁻¹ ^ 2) b] at hsmul
  exact hsmul

theorem finiteQPoch_reverse_scaled_r4_all_b
    (b r : ℂ) (hr : r ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch
        (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) n =
      (-1 : ℂ) ^ n * r ^ (-((2 * n : ℕ) : ℤ)) *
        (base r) ^ (-(Nat.choose n 2 : ℤ)) *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-(r ^ 2)) (base r) n := by
  have hQ0 : base r ≠ 0 := by
    exact pow_ne_zero 4 hr
  have hcancel : r⁻¹ ^ 2 * r ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  have hrQ : r⁻¹ ^ 2 * base r = r ^ 2 := by
    rw [base]
    calc
      r⁻¹ ^ 2 * r ^ 4 = (r⁻¹ ^ 2 * r ^ 2) * r ^ 2 := by ring
      _ = r ^ 2 := by rw [hcancel, one_mul]
  have hparam :
      (b * r⁻¹ ^ 2) * (base r) ^ (1 - (n : ℤ)) =
        b * r ^ 2 * (base r) ^ (-(n : ℤ)) := by
    rw [zpow_one_sub_nat (base r) hQ0 n,
      zpow_neg_nat_eq_inv_pow (base r) n]
    calc
      (b * r⁻¹ ^ 2) * (base r * (base r)⁻¹ ^ n) =
          b * (r⁻¹ ^ 2 * base r) * (base r)⁻¹ ^ n := by ring
      _ = b * r ^ 2 * (base r)⁻¹ ^ n := by rw [hrQ]
  have hfirst := finiteQPoch_reverse_scaled_all_b
    (b * r⁻¹ ^ 2) (base r) hQ0 n
  rw [hparam] at hfirst
  have hscaled := scaledFinitePoch_rescale_r b r (base r) hr n
  rw [hscaled] at hfirst
  have hrz :
      r ^ (-((2 * n : ℕ) : ℤ)) = r⁻¹ ^ (2 * n) :=
    zpow_neg_nat_eq_inv_pow r (2 * n)
  rw [hrz]
  calc
    RNotes.Upstream.finiteQPoch
          (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) n =
        (-1 : ℂ) ^ n * (base r) ^ (-(Nat.choose n 2 : ℤ)) *
          (r⁻¹ ^ (2 * n) *
            PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
              b (-(r ^ 2)) (base r) n) := hfirst
    _ = _ := by ring

/-- The fourth power of a root in the open unit disk is again in the disk. -/
theorem norm_base_lt_one (r : ℂ) (hr : chapterDomain r) :
    ‖base r‖ < 1 := by
  rw [base, norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)

/-- Squaring the chosen root preserves the disk condition. -/
theorem norm_root_sq_lt_one (r : ℂ) (hr : chapterDomain r) :
    ‖r ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)

theorem oddInfiniteReverse (b r : ℂ) (hr0 : r ≠ 0)
    (hQ : ‖base r‖ < 1) (n : ℕ) :
    qPochhammerInfinity
        (b * (base r) ^ (1 - (n : ℤ))) (base r) =
      (-1 : ℂ) ^ n *
        (base r) ^ (-(Nat.choose n 2 : ℤ)) *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-1) (base r) n *
        qPochhammerInfinity (b * base r) (base r) := by
  have hbase0 : base r ≠ 0 := pow_ne_zero 4 hr0
  have hparam :
      (b * (base r) ^ (1 - (n : ℤ))) * (base r) ^ n =
        b * base r := by
    rw [← zpow_natCast (base r) n]
    calc
      (b * (base r) ^ (1 - (n : ℤ))) * (base r) ^ (n : ℤ) =
          b * ((base r) ^ (1 - (n : ℤ)) *
            (base r) ^ (n : ℤ)) := by ring
      _ = b * (base r) ^ ((1 - (n : ℤ)) + (n : ℤ)) := by
        rw [← zpow_add₀ hbase0]
      _ = b * base r := by simp
  have hfin := finiteQPoch_reverse_scaled_all_b b (base r) hbase0 n
  calc
    qPochhammerInfinity
          (b * (base r) ^ (1 - (n : ℤ))) (base r) =
        RNotes.Upstream.finiteQPoch
            (b * (base r) ^ (1 - (n : ℤ))) (base r) n *
          qPochhammerInfinity
            ((b * (base r) ^ (1 - (n : ℤ))) *
              (base r) ^ n) (base r) :=
      qPochhammerInfinity_eq_finite_mul_shift
        (b * (base r) ^ (1 - (n : ℤ))) (base r) hQ n
    _ = RNotes.Upstream.finiteQPoch
          (b * (base r) ^ (1 - (n : ℤ))) (base r) n *
        qPochhammerInfinity (b * base r) (base r) := by rw [hparam]
    _ = _ := by rw [hfin]

theorem evenInfiniteReverse (b r : ℂ) (hr0 : r ≠ 0)
    (hQ : ‖base r‖ < 1) (n : ℕ) :
    qPochhammerInfinity
        (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) =
      (-1 : ℂ) ^ n * r ^ (-((2 * n : ℕ) : ℤ)) *
        (base r) ^ (-(Nat.choose n 2 : ℤ)) *
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-(r ^ 2)) (base r) n *
        qPochhammerInfinity (b * r ^ 2) (base r) := by
  have hbase0 : base r ≠ 0 := pow_ne_zero 4 hr0
  have hparam :
      (b * r ^ 2 * (base r) ^ (-(n : ℤ))) * (base r) ^ n =
        b * r ^ 2 := by
    rw [← zpow_natCast (base r) n]
    calc
      (b * r ^ 2 * (base r) ^ (-(n : ℤ))) *
          (base r) ^ (n : ℤ) =
        (b * r ^ 2) *
          ((base r) ^ (-(n : ℤ)) * (base r) ^ (n : ℤ)) := by ring
      _ = (b * r ^ 2) *
          (base r) ^ (-(n : ℤ) + (n : ℤ)) := by
        rw [← zpow_add₀ hbase0]
      _ = b * r ^ 2 := by simp
  have hfin := finiteQPoch_reverse_scaled_r4_all_b b r hr0 n
  calc
    qPochhammerInfinity
          (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) =
        RNotes.Upstream.finiteQPoch
            (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) n *
          qPochhammerInfinity
            ((b * r ^ 2 * (base r) ^ (-(n : ℤ))) *
              (base r) ^ n) (base r) :=
      qPochhammerInfinity_eq_finite_mul_shift
        (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) hQ n
    _ = RNotes.Upstream.finiteQPoch
          (b * r ^ 2 * (base r) ^ (-(n : ℤ))) (base r) n *
        qPochhammerInfinity (b * r ^ 2) (base r) := by rw [hparam]
    _ = _ := by rw [hfin]

/-! ## Absolute summability of the source factors -/

/-- Away from the degenerate root, the source theta series is absolutely
summable. -/
theorem sourceThetaTerm_summable (r a : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    Summable (sourceThetaTerm r a) := by
  have hprod : (r * a) * (r / a) = r ^ 2 := by
    field_simp [ha]
  have htheta : ThetaSummable (r * a) (r / a) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [hprod]
    exact norm_root_sq_lt_one r hr
  apply htheta.congr
  intro k
  exact (Entry_3_3_3.FTerm_eq_thetaTerm r a hr0 ha k).symm

/-- The quadratic numerator of the unilateral source factor is one theta
summand at base `r^2`. -/
theorem sourceEulerNumerator_eq_thetaNatTerm (r a b : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * a ^ n * b ^ n * r ^ (n ^ 2) =
      thetaNatTerm (-(a * b * r)) (r ^ 2) n := by
  rw [thetaNatTerm]
  rw [show (-(a * b * r)) ^ n =
      (-1 : ℂ) ^ n * a ^ n * b ^ n * r ^ n by
        rw [neg_pow, mul_pow, mul_pow]
        ring]
  rw [show (r ^ 2) ^ Nat.choose n 2 =
      r ^ (2 * Nat.choose n 2) by rw [pow_mul]]
  have hrpow :
      r ^ (n ^ 2) = r ^ n * r ^ (2 * Nat.choose n 2) := by
    rw [← pow_add]
    congr 1
    have htwo := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    omega
  rw [hrpow]
  ring

/-- The unilateral factor on the source left side is absolutely summable. -/
theorem sourceEulerTerm_summable (r a b : ℂ) (hr : chapterDomain r) :
    Summable (sourceEulerTerm r a b) := by
  have hQ := norm_base_lt_one r hr
  obtain ⟨C, hC⟩ :=
    PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (base r) (base r) hQ
      (eulerPochhammerInfinity_ne_zero (base r) hQ)
  have hmajor : Summable
      (fun n : ℕ => C *
        ‖thetaNatTerm (-(a * b * r)) (r ^ 2) n‖) :=
    (summable_thetaNatTerm (-(a * b * r)) (r ^ 2)
      (norm_root_sq_lt_one r hr)).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [sourceEulerTerm, div_eq_mul_inv, norm_mul,
    sourceEulerNumerator_eq_thetaNatTerm]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (norm_nonneg (thetaNatTerm (-(a * b * r)) (r ^ 2) n)))

theorem reflectedThetaTerm_summable (r a : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    Summable (reflectedThetaTerm r a) := by
  have hsource := sourceThetaTerm_summable r a hr hr0 ha
  have hneg : Summable
      (fun J : ℤ => sourceThetaTerm r a (-J)) := by
    simpa [Function.comp_def] using
      ((Equiv.neg ℤ).summable_iff
        (f := sourceThetaTerm r a)).mpr hsource
  apply hneg.congr
  intro J
  simp only [sourceThetaTerm, reflectedThetaTerm, Entry_3_3_3.FTerm]
  rw [neg_sq]
  ring

theorem reflectedTheta_sum_eq_sourceThetaSeries (r a : ℂ) :
    (∑' J : ℤ, reflectedThetaTerm r a J) =
      sourceThetaSeries r a := by
  rw [sourceThetaSeries]
  calc
    (∑' J : ℤ, reflectedThetaTerm r a J) =
        ∑' J : ℤ, sourceThetaTerm r a (-J) := by
      apply tsum_congr
      intro J
      simp only [sourceThetaTerm, reflectedThetaTerm, Entry_3_3_3.FTerm]
      rw [neg_sq]
      ring
    _ = ∑' J : ℤ, sourceThetaTerm r a J :=
      (Equiv.neg ℤ).tsum_eq (sourceThetaTerm r a)

/-- The affine exponent calculation uses no product cancellation. -/
theorem rawDoubleTerm_reindex (r a b : ℂ) (hr0 : r ≠ 0)
    (ha : a ≠ 0) (N : ℤ) (m : ℕ) :
    rawDoubleTerm r a b (N, m) =
      separatedTerm r a b (N + (m : ℤ), m) := by
  have hcross :
      (r ^ (2 * N - 2)) ^ m =
        r ^ ((2 * N - 2) * (m : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
  have hQtri :
      (base r) ^ RNotesQseries.triangular m =
        r ^ ((4 * RNotesQseries.triangular m : ℕ) : ℤ) := by
    rw [base, zpow_natCast, pow_mul]
  have htri := RNotesQseries.two_mul_triangular m
  have hexp :
      (N ^ 2 + (2 * N - 2) * (m : ℤ)) +
          ((4 * RNotesQseries.triangular m : ℕ) : ℤ) =
        (N + (m : ℤ)) ^ 2 + ((m ^ 2 : ℕ) : ℤ) := by
    push_cast
    push_cast at htri
    nlinarith
  have haPow :
      a ^ (-N) = a ^ (-(N + (m : ℤ))) * a ^ (m : ℤ) := by
    rw [← zpow_add₀ ha]
    congr 1
    ring
  have hrPow :
      r ^ (N ^ 2) *
          r ^ ((2 * N - 2) * (m : ℤ)) *
          r ^ ((4 * RNotesQseries.triangular m : ℕ) : ℤ) =
        r ^ ((N + (m : ℤ)) ^ 2) * r ^ ((m ^ 2 : ℕ) : ℤ) := by
    calc
      _ = r ^
          ((N ^ 2 + (2 * N - 2) * (m : ℤ)) +
            ((4 * RNotesQseries.triangular m : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hr0, ← zpow_add₀ hr0]
      _ = r ^ ((N + (m : ℤ)) ^ 2 + ((m ^ 2 : ℕ) : ℤ)) := by
        rw [hexp]
      _ = _ := by
        rw [zpow_add₀ hr0]
  unfold rawDoubleTerm separatedTerm reflectedThetaTerm sourceEulerTerm
  unfold PartII.Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [show (-b : ℂ) = (-1 : ℂ) * b by ring]
  simp only [mul_pow]
  rw [hcross, hQtri, ← zpow_natCast a m,
    ← zpow_natCast r (m ^ 2), div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = ((-1 : ℂ) ^ m * b ^ m) *
          (a ^ (-N) *
            (r ^ (N ^ 2) *
              r ^ ((2 * N - 2) * (m : ℤ)) *
              r ^ ((4 * RNotesQseries.triangular m : ℕ) : ℤ))) *
          (RNotes.Upstream.finiteQPoch (base r) (base r) m)⁻¹ := by
      ring
    _ = ((-1 : ℂ) ^ m * b ^ m) *
          ((a ^ (-(N + (m : ℤ))) * a ^ (m : ℤ)) *
            (r ^ ((N + (m : ℤ)) ^ 2) * r ^ ((m ^ 2 : ℕ) : ℤ))) *
          (RNotes.Upstream.finiteQPoch (base r) (base r) m)⁻¹ := by
      rw [haPow, hrPow]
    _ = (a ^ (-(N + (m : ℤ))) * r ^ ((N + (m : ℤ)) ^ 2)) *
          (((-1 : ℂ) ^ m * a ^ (m : ℤ) * b ^ m *
              r ^ ((m ^ 2 : ℕ) : ℤ)) *
            (RNotes.Upstream.finiteQPoch (base r) (base r) m)⁻¹) := by
      ring

theorem rawDouble_row (r a b : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (N : ℤ) :
    (∑' m : ℕ, rawDoubleTerm r a b (N, m)) =
      shiftedTailTerm r a b N := by
  have hQ := norm_base_lt_one r hr
  have hparam :
      -(-b * r ^ (2 * N - 2)) * base r =
        b * r ^ (2 * (N + 1)) := by
    calc
      -(-b * r ^ (2 * N - 2)) * base r =
          b * (r ^ (2 * N - 2) * r ^ (4 : ℤ)) := by
        rw [show base r = r ^ (4 : ℤ) by
          first | exact (zpow_natCast r 4).symm | (have hsimpa_aux := (zpow_natCast r 4).symm; simp only [base] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (zpow_natCast r 4).symm; simp only [base] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta base; simpa only [base] using (zpow_natCast r 4).symm) | simpa only [base] using (zpow_natCast r 4).symm ]
        ring
      _ = b * r ^ ((2 * N - 2) + 4) := by
        rw [← zpow_add₀ hr0]
      _ = b * r ^ (2 * (N + 1)) := by ring_nf
  calc
    (∑' m : ℕ, rawDoubleTerm r a b (N, m)) =
        a ^ (-N) * r ^ (N ^ 2) *
          PartII.Chapter01.Entry_1_4_6.eulerParameterSeries
            (base r) (-b * r ^ (2 * N - 2)) := by
      rw [PartII.Chapter01.Entry_1_4_6.eulerParameterSeries,
        ← tsum_mul_left]
      apply tsum_congr
      intro m
      rfl
    _ = a ^ (-N) * r ^ (N ^ 2) *
        qPochhammerInfinity
          (-(-b * r ^ (2 * N - 2)) * base r) (base r) := by
      rw [PartII.Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        (base r) (-b * r ^ (2 * N - 2)) hQ]
    _ = shiftedTailTerm r a b N := by
      rw [hparam]
      rfl

theorem separatedTerm_summable (r a b : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    Summable (separatedTerm r a b) := by
  have ht := reflectedThetaTerm_summable r a hr hr0 ha
  have he := sourceEulerTerm_summable r a b hr
  have hmajor : Summable (fun p : ℤ × ℕ =>
      ‖reflectedThetaTerm r a p.1‖ *
        ‖sourceEulerTerm r a b p.2‖) :=
    ht.norm.mul_of_nonneg he.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  intro p
  simp [separatedTerm]

theorem rawDoubleTerm_summable (r a b : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    Summable (rawDoubleTerm r a b) := by
  have hsep := separatedTerm_summable r a b hr hr0 ha
  have hpull : Summable (fun p : ℤ × ℕ =>
      separatedTerm r a b (Entry_3_6_1.evenIndexEquiv p)) := by
    simpa [Function.comp_def] using
      (Entry_3_6_1.evenIndexEquiv.summable_iff
        (f := separatedTerm r a b)).mpr hsep
  apply hpull.congr
  rintro ⟨N, m⟩
  simpa [Entry_3_6_1.evenIndexEquiv] using
    (rawDoubleTerm_reindex r a b hr0 ha N m).symm

theorem shiftedTail_sum_eq_rawDouble (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (ha : a ≠ 0) :
    (∑' N : ℤ, shiftedTailTerm r a b N) =
      ∑' p : ℤ × ℕ, rawDoubleTerm r a b p := by
  have hraw := rawDoubleTerm_summable r a b hr hr0 ha
  calc
    (∑' N : ℤ, shiftedTailTerm r a b N) =
        ∑' N : ℤ, ∑' m : ℕ, rawDoubleTerm r a b (N, m) := by
      apply tsum_congr
      intro N
      exact (rawDouble_row r a b hr hr0 N).symm
    _ = ∑' p : ℤ × ℕ, rawDoubleTerm r a b p :=
      hraw.tsum_prod.symm

theorem rawDouble_sum_eq_separated (r a b : ℂ)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    (∑' p : ℤ × ℕ, rawDoubleTerm r a b p) =
      ∑' p : ℤ × ℕ, separatedTerm r a b p := by
  calc
    (∑' p : ℤ × ℕ, rawDoubleTerm r a b p) =
        ∑' p : ℤ × ℕ,
          separatedTerm r a b (Entry_3_6_1.evenIndexEquiv p) := by
      apply tsum_congr
      rintro ⟨N, m⟩
      simpa [Entry_3_6_1.evenIndexEquiv] using
        rawDoubleTerm_reindex r a b hr0 ha N m
    _ = ∑' p : ℤ × ℕ, separatedTerm r a b p :=
      Entry_3_6_1.evenIndexEquiv.tsum_eq (separatedTerm r a b)

theorem separated_sum_eq_sourceLeft (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (ha : a ≠ 0) :
    (∑' p : ℤ × ℕ, separatedTerm r a b p) =
      sourceLeft r a b := by
  have hsep := separatedTerm_summable r a b hr hr0 ha
  calc
    (∑' p : ℤ × ℕ, separatedTerm r a b p) =
        ∑' J : ℤ, ∑' m : ℕ,
          reflectedThetaTerm r a J * sourceEulerTerm r a b m := by
      simpa [separatedTerm] using hsep.tsum_prod
    _ = ∑' J : ℤ,
        reflectedThetaTerm r a J * sourceEulerSeries r a b := by
      apply tsum_congr
      intro J
      rw [sourceEulerSeries, tsum_mul_left]
    _ = (∑' J : ℤ, reflectedThetaTerm r a J) *
          sourceEulerSeries r a b := by
      rw [tsum_mul_right]
    _ = sourceThetaSeries r a * sourceEulerSeries r a b := by
      rw [reflectedTheta_sum_eq_sourceThetaSeries]
    _ = sourceLeft r a b := rfl

theorem shiftedTail_sum_eq_sourceLeft (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (ha : a ≠ 0) :
    (∑' N : ℤ, shiftedTailTerm r a b N) = sourceLeft r a b := by
  calc
    (∑' N : ℤ, shiftedTailTerm r a b N) =
        ∑' p : ℤ × ℕ, rawDoubleTerm r a b p :=
      shiftedTail_sum_eq_rawDouble r a b hr hr0 ha
    _ = ∑' p : ℤ × ℕ, separatedTerm r a b p :=
      rawDouble_sum_eq_separated r a b hr0 ha
    _ = sourceLeft r a b :=
      separated_sum_eq_sourceLeft r a b hr hr0 ha

/-! ## Four-lane partition of the bilateral index -/

abbrev FourLane := ℕ ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))

def fourLaneToInt : FourLane → ℤ
  | Sum.inl n => Int.ofNat (Nat.succ (2 * n))
  | Sum.inr (Sum.inl n) => Int.negSucc (2 * n)
  | Sum.inr (Sum.inr (Sum.inl n)) =>
      Int.ofNat (Nat.succ (Nat.succ (2 * n)))
  | Sum.inr (Sum.inr (Sum.inr 0)) => Int.ofNat 0
  | Sum.inr (Sum.inr (Sum.inr (Nat.succ n))) =>
      Int.negSucc (Nat.succ (2 * n))

def intToFourLane : ℤ → FourLane
  | Int.ofNat 0 => Sum.inr (Sum.inr (Sum.inr 0))
  | Int.ofNat (Nat.succ m) =>
      if m % 2 = 0 then Sum.inl (m / 2)
      else Sum.inr (Sum.inr (Sum.inl (m / 2)))
  | Int.negSucc m =>
      if m % 2 = 0 then Sum.inr (Sum.inl (m / 2))
      else Sum.inr (Sum.inr (Sum.inr (Nat.succ (m / 2))))

def fourLaneEquiv : FourLane ≃ ℤ where
  toFun := fourLaneToInt
  invFun := intToFourLane
  left_inv := by
    intro x
    rcases x with n | x
    · change intToFourLane (Int.ofNat (Nat.succ (2 * n))) = Sum.inl n
      simp only [intToFourLane]
      rw [if_pos (by omega), show (2 * n) / 2 = n by omega]
    · rcases x with n | x
      · change intToFourLane (Int.negSucc (2 * n)) =
          Sum.inr (Sum.inl n)
        simp only [intToFourLane]
        rw [if_pos (by omega), show (2 * n) / 2 = n by omega]
      · rcases x with n | n
        · change intToFourLane
            (Int.ofNat (Nat.succ (Nat.succ (2 * n)))) =
              Sum.inr (Sum.inr (Sum.inl n))
          simp only [intToFourLane]
          rw [if_neg (by omega), show Nat.succ (2 * n) / 2 = n by omega]
        · cases n with
          | zero => rfl
          | succ n =>
              change intToFourLane (Int.negSucc (Nat.succ (2 * n))) =
                Sum.inr (Sum.inr (Sum.inr (Nat.succ n)))
              simp only [intToFourLane]
              rw [if_neg (by omega),
                show Nat.succ (2 * n) / 2 = n by omega]
  right_inv := by
    intro k
    cases k with
    | ofNat n =>
        cases n with
        | zero => rfl
        | succ m =>
            simp only [intToFourLane]
            by_cases h : m % 2 = 0
            · rw [if_pos h]
              simp only [fourLaneToInt]
              rw [show 2 * (m / 2) = m by omega]
            · rw [if_neg h]
              simp only [fourLaneToInt]
              rw [show Nat.succ (2 * (m / 2)) = m by omega]
    | negSucc m =>
        simp only [intToFourLane]
        by_cases h : m % 2 = 0
        · rw [if_pos h]
          simp only [fourLaneToInt]
          rw [show 2 * (m / 2) = m by omega]
        · rw [if_neg h]
          simp only [fourLaneToInt]
          rw [show Nat.succ (2 * (m / 2)) = m by omega]

@[simp] theorem fourLaneEquiv_A (n : ℕ) :
    fourLaneEquiv (Sum.inl n) = ((2 * n + 1 : ℕ) : ℤ) := by rfl

@[simp] theorem fourLaneEquiv_B (n : ℕ) :
    fourLaneEquiv (Sum.inr (Sum.inl n)) =
      -((2 * n + 1 : ℕ) : ℤ) := by rfl

@[simp] theorem fourLaneEquiv_C (n : ℕ) :
    fourLaneEquiv (Sum.inr (Sum.inr (Sum.inl n))) =
      ((2 * (n + 1) : ℕ) : ℤ) := by rfl

@[simp] theorem fourLaneEquiv_D (n : ℕ) :
    fourLaneEquiv (Sum.inr (Sum.inr (Sum.inr n))) =
      -((2 * n : ℕ) : ℤ) := by
  cases n <;> rfl

theorem tsum_fourLane (f : ℤ → ℂ) (hf : Summable f) :
    (∑' k : ℤ, f k) =
      (∑' n : ℕ, f (((2 * n + 1 : ℕ) : ℤ))) +
        ((∑' n : ℕ, f (-((2 * n + 1 : ℕ) : ℤ))) +
          ((∑' n : ℕ, f (((2 * (n + 1) : ℕ) : ℤ))) +
            (∑' n : ℕ, f (-((2 * n : ℕ) : ℤ))))) := by
  let g : FourLane → ℂ := fun x => f (fourLaneEquiv x)
  have hg : Summable g := by
    simpa [g, Function.comp_def] using
      (fourLaneEquiv.summable_iff (f := f)).mpr hf
  have hA : Summable (fun n : ℕ => g (Sum.inl n)) := by
    apply hg.comp_injective
    intro m n h
    simpa using h
  have hB : Summable (fun n : ℕ => g (Sum.inr (Sum.inl n))) := by
    apply hg.comp_injective
    intro m n h
    simpa using h
  have hC : Summable
      (fun n : ℕ => g (Sum.inr (Sum.inr (Sum.inl n)))) := by
    apply hg.comp_injective
    intro m n h
    simpa using h
  have hD : Summable
      (fun n : ℕ => g (Sum.inr (Sum.inr (Sum.inr n)))) := by
    apply hg.comp_injective
    intro m n h
    simpa using h
  have hsplit :
      HasSum g
        ((∑' n : ℕ, g (Sum.inl n)) +
          ((∑' n : ℕ, g (Sum.inr (Sum.inl n))) +
            ((∑' n : ℕ, g (Sum.inr (Sum.inr (Sum.inl n)))) +
              (∑' n : ℕ, g (Sum.inr (Sum.inr (Sum.inr n))))))) := by
    apply HasSum.sum
    · simpa [Function.comp_def] using hA.hasSum
    · apply HasSum.sum
      · simpa [Function.comp_def] using hB.hasSum
      · apply HasSum.sum
        · simpa [Function.comp_def] using hC.hasSum
        · simpa [Function.comp_def] using hD.hasSum
  calc
    (∑' k : ℤ, f k) = ∑' x : FourLane, g x := by
      simpa [g, Function.comp_def] using (fourLaneEquiv.tsum_eq f).symm
    _ = _ := by
      simpa [g] using hsplit.tsum_eq

theorem shiftedTailTerm_summable (r a b : ℂ) (hr : chapterDomain r)
    (hr0 : r ≠ 0) (ha : a ≠ 0) :
    Summable (shiftedTailTerm r a b) := by
  have hraw := rawDoubleTerm_summable r a b hr hr0 ha
  have hrows : Summable
      (fun N : ℤ => ∑' m : ℕ, rawDoubleTerm r a b (N, m)) :=
    hraw.prod
  apply hrows.congr
  intro N
  exact rawDouble_row r a b hr hr0 N

private theorem base_zpow (r : ℂ) (z : ℤ) :
    (base r) ^ z = r ^ (4 * z) := by
  simpa [base, zpow_natCast] using
    (zpow_mul r (4 : ℤ) z).symm

private theorem choose_succ_two_eq_triangular (n : ℕ) :
    Nat.choose (n + 1) 2 = RNotesQseries.triangular n := by
  rw [Nat.choose_two_right, RNotesQseries.triangular]
  simp [Nat.mul_comm]

theorem shiftedTailTerm_positiveOdd (r a b : ℂ) (n : ℕ) :
    shiftedTailTerm r a b (((2 * n + 1 : ℕ) : ℤ)) =
      oddPositiveTerm r a b n := by
  have haPow :
      a ^ (-(((2 * n + 1 : ℕ) : ℤ))) = (a⁻¹) ^ (2 * n + 1) :=
    zpow_neg_nat_eq_inv_pow a (2 * n + 1)
  have hrPow :
      r ^ ((((2 * n + 1 : ℕ) : ℤ)) ^ 2) =
        r ^ ((2 * n + 1) ^ 2) := by
    rw [show (((2 * n + 1 : ℕ) : ℤ)) ^ 2 =
        (((2 * n + 1) ^ 2 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have hparam :
      b * r ^ (2 * ((((2 * n + 1 : ℕ) : ℤ)) + 1)) =
        b * base r * (base r) ^ n := by
    rw [show 2 * ((((2 * n + 1 : ℕ) : ℤ)) + 1) =
        (((4 * (n + 1) : ℕ) : ℤ)) by push_cast; ring,
      zpow_natCast, show 4 * (n + 1) = 4 + 4 * n by omega,
      pow_add, base, pow_mul]
    ring
  rw [shiftedTailTerm, oddPositiveTerm, haPow, hrPow, hparam]

theorem shiftedTailTerm_positiveEven (r a b : ℂ) (n : ℕ) :
    shiftedTailTerm r a b (((2 * (n + 1) : ℕ) : ℤ)) =
      evenPositiveTerm r a b n := by
  have haPow :
      a ^ (-(((2 * (n + 1) : ℕ) : ℤ))) =
        (a⁻¹) ^ (2 * (n + 1)) :=
    zpow_neg_nat_eq_inv_pow a (2 * (n + 1))
  have hrPow :
      r ^ ((((2 * (n + 1) : ℕ) : ℤ)) ^ 2) =
        (base r) ^ ((n + 1) ^ 2) := by
    rw [show (((2 * (n + 1) : ℕ) : ℤ)) ^ 2 =
        (((4 * (n + 1) ^ 2 : ℕ) : ℤ)) by push_cast; ring,
      zpow_natCast, base, pow_mul]
  have hparam :
      b * r ^ (2 * ((((2 * (n + 1) : ℕ) : ℤ)) + 1)) =
        b * r ^ 2 * (base r) ^ (n + 1) := by
    rw [show 2 * ((((2 * (n + 1) : ℕ) : ℤ)) + 1) =
        (((2 + 4 * (n + 1) : ℕ) : ℤ)) by push_cast; ring,
      zpow_natCast, pow_add, base, pow_mul]
    ring
  rw [shiftedTailTerm, evenPositiveTerm, haPow, hrPow, hparam]

theorem shiftedTailTerm_negativeOdd (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (n : ℕ) :
    shiftedTailTerm r a b (-((2 * n + 1 : ℕ) : ℤ)) =
      qPochhammerInfinity (b * base r) (base r) *
        oddNegativeTerm r a b n := by
  have hQ := norm_base_lt_one r hr
  have hparam :
      b * r ^ (2 * (-((2 * n + 1 : ℕ) : ℤ) + 1)) =
        b * (base r) ^ (1 - (((n + 1 : ℕ) : ℤ))) := by
    calc
      b * r ^ (2 * (-((2 * n + 1 : ℕ) : ℤ) + 1)) =
          b * r ^ (4 * (1 - (((n + 1 : ℕ) : ℤ)))) := by
        congr 2
        push_cast
        ring
      _ = b * (base r) ^ (1 - (((n + 1 : ℕ) : ℤ))) := by
        rw [base_zpow]
  have haPow :
      a ^ (-(-((2 * n + 1 : ℕ) : ℤ))) =
        a ^ (2 * n + 1 : ℕ) := by
    rw [neg_neg, zpow_natCast]
  have hrPow :
      r ^ ((-((2 * n + 1 : ℕ) : ℤ)) ^ 2) =
        r ^ ((2 * n + 1) ^ 2 : ℕ) := by
    calc
      _ = r ^ ((((2 * n + 1) ^ 2 : ℕ) : ℤ)) := by
        congr 1
      _ = _ := zpow_natCast r ((2 * n + 1) ^ 2)
  have hchoose := choose_succ_two_eq_triangular n
  have htriZ :
      2 * (RNotesQseries.triangular n : ℤ) =
        (n : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast RNotesQseries.two_mul_triangular n
  have hscalar :
      r ^ ((2 * n + 1) ^ 2 : ℕ) *
          (base r) ^ (-(Nat.choose (n + 1) 2 : ℤ)) =
        r * (base r) ^ RNotesQseries.triangular n := by
    rw [hchoose]
    calc
      r ^ ((2 * n + 1) ^ 2 : ℕ) *
          (base r) ^ (-(RNotesQseries.triangular n : ℤ)) =
        r ^ ((((2 * n + 1) ^ 2 : ℕ) : ℤ)) *
          r ^ (4 * (-(RNotesQseries.triangular n : ℤ))) := by
            rw [← zpow_natCast r ((2 * n + 1) ^ 2), base_zpow]
      _ = r ^
          (((((2 * n + 1) ^ 2 : ℕ) : ℤ)) +
            4 * (-(RNotesQseries.triangular n : ℤ))) := by
        rw [← zpow_add₀ hr0]
      _ = r ^ (1 + 4 * (RNotesQseries.triangular n : ℤ)) := by
        congr 1
        push_cast
        nlinarith [htriZ]
      _ = r ^ (1 : ℤ) *
          r ^ (4 * (RNotesQseries.triangular n : ℤ)) := by
        rw [zpow_add₀ hr0]
      _ = r * (base r) ^ RNotesQseries.triangular n := by
        rw [← zpow_natCast (base r)
          (RNotesQseries.triangular n), base_zpow]
        simp
  have hinf := oddInfiniteReverse b r hr0 hQ (n + 1)
  unfold shiftedTailTerm oddNegativeTerm
  rw [haPow, hrPow, hparam, hinf]
  calc
    _ = (-1 : ℂ) ^ (n + 1) * a ^ (2 * n + 1) *
          (r ^ ((2 * n + 1) ^ 2 : ℕ) *
            (base r) ^ (-(Nat.choose (n + 1) 2 : ℤ))) *
          PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
            b (-1) (base r) (n + 1) *
          qPochhammerInfinity (b * base r) (base r) := by ring
    _ = (-1 : ℂ) ^ (n + 1) * a ^ (2 * n + 1) *
          (r * (base r) ^ RNotesQseries.triangular n) *
          PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
            b (-1) (base r) (n + 1) *
          qPochhammerInfinity (b * base r) (base r) := by rw [hscalar]
    _ = qPochhammerInfinity (b * base r) (base r) *
          ((-1 : ℂ) ^ (n + 1) * a ^ (2 * n + 1) * r *
            (base r) ^ RNotesQseries.triangular n *
            PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
              b (-1) (base r) (n + 1)) := by ring

theorem shiftedTailTerm_negativeEven (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (n : ℕ) :
    shiftedTailTerm r a b (-((2 * n : ℕ) : ℤ)) =
      qPochhammerInfinity (b * r ^ 2) (base r) *
        evenNegativeTerm r a b n := by
  have hQ := norm_base_lt_one r hr
  have hparam :
      b * r ^ (2 * (-((2 * n : ℕ) : ℤ) + 1)) =
        b * r ^ 2 * (base r) ^ (-(n : ℤ)) := by
    calc
      b * r ^ (2 * (-((2 * n : ℕ) : ℤ) + 1)) =
          b * r ^ (2 + 4 * (-(n : ℤ))) := by
        congr 2
        push_cast
        ring
      _ = b * (r ^ (2 : ℤ) * r ^ (4 * (-(n : ℤ)))) := by
        rw [zpow_add₀ hr0]
      _ = b * (r ^ (2 : ℤ) * (base r) ^ (-(n : ℤ))) := by
        rw [base_zpow]
      _ = b * r ^ 2 * (base r) ^ (-(n : ℤ)) := by
        rw [mul_assoc]
        rfl
  have haPow :
      a ^ (-(-((2 * n : ℕ) : ℤ))) = a ^ (2 * n : ℕ) := by
    rw [neg_neg, zpow_natCast]
  have hrPow :
      r ^ ((-((2 * n : ℕ) : ℤ)) ^ 2) = r ^ (4 * n ^ 2 : ℕ) := by
    calc
      _ = r ^ (((4 * n ^ 2 : ℕ) : ℤ)) := by
        congr 1
        push_cast
        ring
      _ = _ := zpow_natCast r (4 * n ^ 2)
  have hchooseZ :
      2 * (Nat.choose n 2 : ℤ) + (n : ℤ) = (n : ℤ) ^ 2 := by
    exact_mod_cast
      PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  have hscalar :
      r ^ (4 * n ^ 2 : ℕ) * r ^ (-((2 * n : ℕ) : ℤ)) *
          (base r) ^ (-(Nat.choose n 2 : ℤ)) =
        r ^ (2 * n ^ 2) := by
    calc
      r ^ (4 * n ^ 2 : ℕ) * r ^ (-((2 * n : ℕ) : ℤ)) *
          (base r) ^ (-(Nat.choose n 2 : ℤ)) =
        r ^ (((4 * n ^ 2 : ℕ) : ℤ)) *
          r ^ (-((2 * n : ℕ) : ℤ)) *
          r ^ (4 * (-(Nat.choose n 2 : ℤ))) := by
            rw [← zpow_natCast r (4 * n ^ 2), base_zpow]
      _ = r ^
          (((4 * n ^ 2 : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) +
            4 * (-(Nat.choose n 2 : ℤ))) := by
        rw [← zpow_add₀ hr0, ← zpow_add₀ hr0]
        congr 1
      _ = r ^ (((2 * n ^ 2 : ℕ) : ℤ)) := by
        congr 1
        push_cast
        nlinarith [hchooseZ]
      _ = r ^ (2 * n ^ 2 : ℕ) := zpow_natCast r (2 * n ^ 2)
  have hinf := evenInfiniteReverse b r hr0 hQ n
  unfold shiftedTailTerm evenNegativeTerm
  rw [haPow, hrPow, hparam, hinf]
  calc
    _ = (-1 : ℂ) ^ n * a ^ (2 * n) *
          (r ^ (4 * n ^ 2 : ℕ) * r ^ (-((2 * n : ℕ) : ℤ)) *
            (base r) ^ (-(Nat.choose n 2 : ℤ))) *
          PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
            b (-(r ^ 2)) (base r) n *
          qPochhammerInfinity (b * r ^ 2) (base r) := by ring
    _ = (-1 : ℂ) ^ n * a ^ (2 * n) * r ^ (2 * n ^ 2 : ℕ) *
          PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
            b (-(r ^ 2)) (base r) n *
          qPochhammerInfinity (b * r ^ 2) (base r) := by rw [hscalar]
    _ = qPochhammerInfinity (b * r ^ 2) (base r) *
          ((-1 : ℂ) ^ n * a ^ (2 * n) * r ^ (2 * n ^ 2 : ℕ) *
            PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
              b (-(r ^ 2)) (base r) n) := by ring

theorem shiftedTail_sum_eq_correctedRight_nonzero (r a b : ℂ)
    (hr : chapterDomain r) (hr0 : r ≠ 0) (ha : a ≠ 0) :
    (∑' N : ℤ, shiftedTailTerm r a b N) = correctedRight r a b := by
  have hs := shiftedTailTerm_summable r a b hr hr0 ha
  have hA :
      (∑' n : ℕ,
        shiftedTailTerm r a b (((2 * n + 1 : ℕ) : ℤ))) =
        oddPositiveSeries r a b := by
    rw [oddPositiveSeries]
    apply tsum_congr
    exact shiftedTailTerm_positiveOdd r a b
  have hB :
      (∑' n : ℕ,
        shiftedTailTerm r a b (-((2 * n + 1 : ℕ) : ℤ))) =
        qPochhammerInfinity (b * base r) (base r) *
          oddNegativeSeries r a b := by
    rw [oddNegativeSeries, ← tsum_mul_left]
    apply tsum_congr
    exact shiftedTailTerm_negativeOdd r a b hr hr0
  have hC :
      (∑' n : ℕ,
        shiftedTailTerm r a b (((2 * (n + 1) : ℕ) : ℤ))) =
        evenPositiveSeries r a b := by
    rw [evenPositiveSeries]
    apply tsum_congr
    exact shiftedTailTerm_positiveEven r a b
  have hD :
      (∑' n : ℕ,
        shiftedTailTerm r a b (-((2 * n : ℕ) : ℤ))) =
        qPochhammerInfinity (b * r ^ 2) (base r) *
          evenNegativeSeries r a b := by
    rw [evenNegativeSeries, ← tsum_mul_left]
    apply tsum_congr
    exact shiftedTailTerm_negativeEven r a b hr hr0
  rw [tsum_fourLane (shiftedTailTerm r a b) hs, hA, hB, hC, hD]
  unfold correctedRight
  ring

/-! ## Absolute summability of the continued lanes -/

/-- A q-Pochhammer tail whose parameter is shifted geometrically is bounded
uniformly in the shift. -/
theorem exists_shiftedTail_norm_bound (W Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ,
      ‖qPochhammerInfinity (W * Q ^ n) Q‖ ≤ L := by
  have ht : Tendsto
      (fun n : ℕ => qPochhammerInfinity (W * Q ^ n) Q)
      atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow W Q hQ
  obtain ⟨L, hL⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => qPochhammerInfinity (W * Q ^ n) Q) ht).exists_norm_le
  refine ⟨L, ?_, ?_⟩
  · exact (norm_nonneg (qPochhammerInfinity W Q)).trans
      (hL (qPochhammerInfinity W Q) ⟨0, by simp⟩)
  · intro n
    exact hL _ ⟨n, rfl⟩

private theorem pow_mul_triangular_eq_theta (x q : ℂ) (n : ℕ) :
    x ^ n * q ^ RNotesQseries.triangular n =
      thetaNatTerm (x * q) q n := by
  rw [thetaNatTerm, RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add, mul_pow]
  ring

private theorem pow_mul_square_eq_theta (x q : ℂ) (n : ℕ) :
    x ^ n * q ^ (n ^ 2) =
      thetaNatTerm (x * q) (q ^ 2) n := by
  have hexp : n ^ 2 = n + 2 * Nat.choose n 2 := by
    have hchoose :=
      PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    omega
  unfold thetaNatTerm
  rw [hexp, pow_add, mul_pow, pow_mul]
  ring

/-- The odd positive scalar is a fixed factor times a quadratic theta
summand. -/
theorem oddPositiveWeight_eq_thetaNatTerm (r a : ℂ) (n : ℕ) :
    (a⁻¹) ^ (2 * n + 1) * r ^ ((2 * n + 1) ^ 2) =
      a⁻¹ * r *
        thetaNatTerm ((a⁻¹) ^ 2 * (base r) ^ 2) ((base r) ^ 2) n := by
  have haPow :
      (a⁻¹) ^ (2 * n + 1) = a⁻¹ * ((a⁻¹) ^ 2) ^ n := by
    rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_mul]
    simp
  have hrPow :
      r ^ ((2 * n + 1) ^ 2) = r * (base r) ^ (n ^ 2 + n) := by
    rw [show (2 * n + 1) ^ 2 = 1 + 4 * (n ^ 2 + n) by nlinarith,
      pow_add, pow_mul, base]
    simp
  have hQWeight :
      thetaNatTerm ((a⁻¹) ^ 2 * (base r) ^ 2) ((base r) ^ 2) n =
        ((a⁻¹) ^ 2) ^ n * (base r) ^ (n ^ 2 + n) := by
    rw [thetaNatTerm, mul_pow]
    have hbasePow :
        ((base r) ^ 2) ^ n * ((base r) ^ 2) ^ Nat.choose n 2 =
          (base r) ^ (n ^ 2 + n) := by
      calc
        ((base r) ^ 2) ^ n * ((base r) ^ 2) ^ Nat.choose n 2 =
            (base r) ^ (2 * n) *
              (base r) ^ (2 * Nat.choose n 2) := by
                rw [← pow_mul, ← pow_mul]
        _ = (base r) ^ (2 * n + 2 * Nat.choose n 2) := by
          rw [pow_add]
        _ = (base r) ^ (n ^ 2 + n) := by
          congr 1
          have htwo := PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
          omega
    calc
      ((a⁻¹) ^ 2) ^ n * ((base r) ^ 2) ^ n *
          ((base r) ^ 2) ^ Nat.choose n 2 =
          ((a⁻¹) ^ 2) ^ n *
            (((base r) ^ 2) ^ n *
              ((base r) ^ 2) ^ Nat.choose n 2) := by ring
      _ = ((a⁻¹) ^ 2) ^ n * (base r) ^ (n ^ 2 + n) := by
        rw [hbasePow]
  rw [haPow, hrPow, hQWeight]
  ring

/-- The odd positive continued series is absolutely summable for arbitrary
`b`. -/
theorem oddPositiveTerm_summable (r a b : ℂ) (hr : chapterDomain r) :
    Summable (oddPositiveTerm r a b) := by
  have hQ := norm_base_lt_one r hr
  have hQ2 : ‖(base r) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (base r)) hQ (by norm_num)
  obtain ⟨L, hL0, hL⟩ :=
    exists_shiftedTail_norm_bound (b * base r) (base r) hQ
  have hmajor : Summable (fun n : ℕ =>
      (L * ‖a⁻¹ * r‖) *
        ‖thetaNatTerm
          ((a⁻¹) ^ 2 * (base r) ^ 2) ((base r) ^ 2) n‖) :=
    (summable_thetaNatTerm
      ((a⁻¹) ^ 2 * (base r) ^ 2) ((base r) ^ 2) hQ2).norm.mul_left
        (L * ‖a⁻¹ * r‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [oddPositiveTerm, oddPositiveWeight_eq_thetaNatTerm, norm_mul,
    norm_mul]
  have htail := hL n
  calc
    ‖a⁻¹ * r‖ *
          ‖thetaNatTerm ((a⁻¹) ^ 2 * (base r) ^ 2)
            ((base r) ^ 2) n‖ *
          ‖qPochhammerInfinity (b * base r * (base r) ^ n) (base r)‖ ≤
        ‖a⁻¹ * r‖ *
          ‖thetaNatTerm ((a⁻¹) ^ 2 * (base r) ^ 2)
            ((base r) ^ 2) n‖ * L := by
      gcongr
    _ = (L * ‖a⁻¹ * r‖) *
          ‖thetaNatTerm ((a⁻¹) ^ 2 * (base r) ^ 2)
            ((base r) ^ 2) n‖ := by ring

theorem oddNegativeTerm_summable (r a b : ℂ) (hr : chapterDomain r) :
    Summable (oddNegativeTerm r a b) := by
  have hQ := norm_base_lt_one r hr
  let C : ℝ := ‖b‖ + 1
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have htheta : Summable
      (thetaNatTerm
        (((C : ℂ) * a ^ 2) * base r) (base r)) :=
    summable_thetaNatTerm
      (((C : ℂ) * a ^ 2) * base r) (base r) hQ
  have hmajor : Summable (fun k : ℕ =>
      (C * ‖a‖ * ‖r‖) *
        ‖thetaNatTerm
          (((C : ℂ) * a ^ 2) * base r) (base r) k‖) :=
    htheta.norm.mul_left (C * ‖a‖ * ‖r‖)
  apply hmajor.of_norm_bounded
  intro k
  have hscaled :
      ‖PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        b (-1) (base r) (k + 1)‖ ≤ C ^ (k + 1) := by
    simpa [C] using
      (PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b (-1) (base r) hQ (k + 1))
  have haPow :
      ‖a‖ ^ (2 * k + 1) = ‖a‖ * (‖a‖ ^ 2) ^ k := by
    rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_one]
    rw [show ‖a‖ ^ (2 * k) = (‖a‖ ^ 2) ^ k by rw [pow_mul]]
  have hCPow : C ^ (k + 1) = C * C ^ k := by
    rw [pow_succ]
    ring
  rw [oddNegativeTerm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ‖a‖ ^ (2 * k + 1) * ‖r‖ *
          ‖base r‖ ^ RNotesQseries.triangular k * C ^ (k + 1) := by
      gcongr
    _ = (C * ‖a‖ * ‖r‖) *
        ‖(((C : ℂ) * a ^ 2) ^ k *
          (base r) ^ RNotesQseries.triangular k)‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hC0]
      rw [haPow, hCPow, mul_pow]
      ring
    _ = (C * ‖a‖ * ‖r‖) *
        ‖thetaNatTerm
          (((C : ℂ) * a ^ 2) * base r) (base r) k‖ := by
      rw [pow_mul_triangular_eq_theta]

private theorem evenPositiveWeight_eq_thetaNatTerm
    (r a : ℂ) (n : ℕ) :
    (a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2) =
      thetaNatTerm ((a⁻¹) ^ 2 * base r) ((base r) ^ 2) n := by
  rw [show (a⁻¹) ^ (2 * n) = ((a⁻¹) ^ 2) ^ n by rw [pow_mul]]
  exact pow_mul_square_eq_theta ((a⁻¹) ^ 2) (base r) n

theorem evenPositiveTerm_summable (r a b : ℂ) (hr : chapterDomain r) :
    Summable (evenPositiveTerm r a b) := by
  by_cases hr0 : r = 0
  · subst r
    apply summable_zero.congr
    intro n
    simp [evenPositiveTerm, base]
  by_cases ha : a = 0
  · subst a
    apply summable_zero.congr
    intro n
    simp [evenPositiveTerm]
  have hs := shiftedTailTerm_summable r a b hr hr0 ha
  have he : Function.Injective
      (fun n : ℕ => (((2 * (n + 1) : ℕ) : ℤ))) := by
    intro m n hmn
    dsimp at hmn
    have hnat : 2 * (m + 1) = 2 * (n + 1) := by
      exact_mod_cast hmn
    omega
  have hcomp : Summable (fun n : ℕ =>
      shiftedTailTerm r a b (((2 * (n + 1) : ℕ) : ℤ))) :=
    hs.comp_injective he
  apply hcomp.congr
  intro n
  exact shiftedTailTerm_positiveEven r a b n

theorem evenNegativeTerm_summable (r a b : ℂ) (hr : chapterDomain r) :
    Summable (evenNegativeTerm r a b) := by
  have hQ := norm_base_lt_one r hr
  have hbase : ‖(r ^ 2) ^ 2‖ < 1 := by
    rw [show (r ^ 2) ^ 2 = base r by simp only [base]; ring]
    exact hQ
  let C : ℝ := ‖b‖ + ‖r ^ 2‖
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmajor : Summable (fun n : ℕ =>
      ‖thetaNatTerm
        (((C : ℂ) * a ^ 2) * r ^ 2) ((r ^ 2) ^ 2) n‖) :=
    (summable_thetaNatTerm
      (((C : ℂ) * a ^ 2) * r ^ 2) ((r ^ 2) ^ 2) hbase).norm
  apply hmajor.of_norm_bounded
  intro n
  have hscaled :
      ‖PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        b (-(r ^ 2)) (base r) n‖ ≤ C ^ n := by
    simpa only [C, norm_neg] using
      (PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b (-(r ^ 2)) (base r) hQ n)
  rw [evenNegativeTerm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ‖a‖ ^ (2 * n) * ‖r‖ ^ (2 * n ^ 2) * C ^ n := by
      gcongr
    _ = ‖(((C : ℂ) * a ^ 2) ^ n * (r ^ 2) ^ (n ^ 2))‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hC0]
      rw [show ‖a‖ ^ (2 * n) = (‖a‖ ^ 2) ^ n by rw [pow_mul],
        show ‖r‖ ^ (2 * n ^ 2) = (‖r‖ ^ 2) ^ (n ^ 2) by rw [pow_mul],
        mul_pow]
      ring
    _ = ‖thetaNatTerm
        (((C : ℂ) * a ^ 2) * r ^ 2) ((r ^ 2) ^ 2) n‖ := by
      rw [pow_mul_square_eq_theta]

/-! ## The degenerate root -/

theorem FTerm_zero_left_of_ne_zero (a : ℂ) (k : ℤ) (hk : k ≠ 0) :
    Entry_3_3_3.FTerm 0 a k = 0 := by
  have hsq : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rw [Entry_3_3_3.FTerm, zero_zpow _ hsq]
  simp

@[simp] theorem sourceThetaSeries_zero (a : ℂ) :
    sourceThetaSeries 0 a = 1 := by
  rw [sourceThetaSeries, tsum_eq_single 0]
  · simp [sourceThetaTerm, Entry_3_3_3.FTerm]
  · intro k hk
    exact FTerm_zero_left_of_ne_zero a k hk

@[simp] theorem sourceEulerSeries_zero (a b : ℂ) :
    sourceEulerSeries 0 a b = 1 := by
  rw [sourceEulerSeries, tsum_eq_single 0]
  · simp [sourceEulerTerm]
  · intro n hn
    have hsq : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    rw [sourceEulerTerm, show base 0 = 0 by simp [base],
      PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
      zero_pow hsq]
    simp

@[simp] theorem sourceLeft_zero (a b : ℂ) :
    sourceLeft 0 a b = 1 := by
  simp [sourceLeft]

@[simp] theorem oddPositiveTerm_zero (a b : ℂ) (n : ℕ) :
    oddPositiveTerm 0 a b n = 0 := by
  have hpos : 0 < (2 * n + 1) ^ 2 := by positivity
  rw [oddPositiveTerm, zero_pow (Nat.ne_of_gt hpos)]
  simp

@[simp] theorem oddPositiveSeries_zero (a b : ℂ) :
    oddPositiveSeries 0 a b = 0 := by
  rw [oddPositiveSeries]
  calc
    (∑' n : ℕ, oddPositiveTerm 0 a b n) =
        ∑' _n : ℕ, (0 : ℂ) := by
      apply tsum_congr
      intro n
      exact oddPositiveTerm_zero a b n
    _ = 0 := tsum_zero

@[simp] theorem oddNegativeTerm_zero (a b : ℂ) (k : ℕ) :
    oddNegativeTerm 0 a b k = 0 := by
  simp [oddNegativeTerm]

@[simp] theorem oddNegativeSeries_zero (a b : ℂ) :
    oddNegativeSeries 0 a b = 0 := by
  simp [oddNegativeSeries]

@[simp] theorem evenPositiveTerm_zero (a b : ℂ) (k : ℕ) :
    evenPositiveTerm 0 a b k = 0 := by
  have hk1 : k + 1 ≠ 0 := by omega
  have hexp : (k + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hk1
  rw [evenPositiveTerm, show base 0 = 0 by simp [base], zero_pow hexp]
  simp

@[simp] theorem evenPositiveSeries_zero (a b : ℂ) :
    evenPositiveSeries 0 a b = 0 := by
  simp [evenPositiveSeries]

@[simp] theorem evenNegativeTerm_zero_index (a b : ℂ) :
    evenNegativeTerm 0 a b 0 = 1 := by
  simp [evenNegativeTerm,
    PartII.Chapter01.Entry_1_3_2.scaledFinitePoch_zero]

theorem evenNegativeTerm_zero_of_ne_zero
    (a b : ℂ) (n : ℕ) (hn : n ≠ 0) :
    evenNegativeTerm 0 a b n = 0 := by
  have hexp : 2 * n ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hn)
  simp [evenNegativeTerm, hexp]

@[simp] theorem evenNegativeSeries_zero (a b : ℂ) :
    evenNegativeSeries 0 a b = 1 := by
  rw [evenNegativeSeries, tsum_eq_single 0]
  · exact evenNegativeTerm_zero_index a b
  · intro n hn
    exact evenNegativeTerm_zero_of_ne_zero a b n hn

@[simp] theorem correctedRight_zero (a b : ℂ) :
    correctedRight 0 a b = 1 := by
  simp [correctedRight, base,
    PartII.Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

theorem correctedIdentity_zero (a b : ℂ) :
    sourceLeft 0 a b = correctedRight 0 a b := by
  simp

theorem correctedIdentity (r a b : ℂ) (hr : chapterDomain r)
    (ha : a ≠ 0) : correctedStatement r a b := by
  by_cases hr0 : r = 0
  · subst r
    exact correctedIdentity_zero a b
  · exact (shiftedTail_sum_eq_sourceLeft r a b hr hr0 ha).symm.trans
      (shiftedTail_sum_eq_correctedRight_nonzero r a b hr hr0 ha)

private theorem literalOddPositiveTerm_regular
    (r a b : ℂ) (hQ : ‖base r‖ < 1)
    (hOddDen : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (b * base r) (base r) n ≠ 0)
    (n : ℕ) :
    qPochhammerInfinity (b * base r) (base r) *
        (a⁻¹ * r * literalOddPositiveTerm r a b n) =
      oddPositiveTerm r a b n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (b * base r) (base r) hQ n
  have hcancel :
      qPochhammerInfinity (b * base r) (base r) /
          RNotes.Upstream.finiteQPoch (b * base r) (base r) n =
        qPochhammerInfinity
          ((b * base r) * (base r) ^ n) (base r) := by
    apply (div_eq_iff (hOddDen n)).2
    simpa [mul_comm] using hsplit
  have haPow :
      (a⁻¹) ^ (2 * n + 1) = a⁻¹ * (a⁻¹) ^ (2 * n) := by
    rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add, pow_one]
  have hrPow :
      r ^ ((2 * n + 1) ^ 2) =
        r * (base r) ^ (n ^ 2 + n) := by
    rw [show (2 * n + 1) ^ 2 = 1 + 4 * (n ^ 2 + n) by ring,
      pow_add, pow_one]
    rw [show r ^ (4 * (n ^ 2 + n)) =
        (base r) ^ (n ^ 2 + n) by rw [base, pow_mul]]
  rw [literalOddPositiveTerm, oddPositiveTerm, haPow, hrPow]
  calc
    qPochhammerInfinity (b * base r) (base r) *
          (a⁻¹ * r *
            (((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2 + n)) /
              RNotes.Upstream.finiteQPoch
                (b * base r) (base r) n)) =
        (a⁻¹ * r *
          ((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2 + n))) *
          (qPochhammerInfinity (b * base r) (base r) /
            RNotes.Upstream.finiteQPoch
              (b * base r) (base r) n) := by ring
    _ = (a⁻¹ * r *
          ((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2 + n))) *
          qPochhammerInfinity
            ((b * base r) * (base r) ^ n) (base r) := by rw [hcancel]
    _ = _ := by ring

private theorem literalOddNegativeTerm_regular
    (r a b : ℂ) (hb : b ≠ 0) (k : ℕ) :
    a⁻¹ * r * literalOddNegativeTerm r a b k =
      oddNegativeTerm r a b k := by
  have hpoly := oddParameterPolynomial b (base r) hb (k + 1)
  have hpoly' :
      b ^ (k + 1) *
          RNotes.Upstream.finiteQPoch (1 / b) (base r) (k + 1) =
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-1) (base r) (k + 1) := by
    simpa [mul_comm] using hpoly
  rw [literalOddNegativeTerm, oddNegativeTerm, ← hpoly']
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
  by_cases ha : a = 0
  · subst a
    simp
  · field_simp [ha]
    ring

private theorem literalEvenPositiveTerm_regular
    (r a b : ℂ) (hQ : ‖base r‖ < 1)
    (hEvenDen : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n ≠ 0)
    (k : ℕ) :
    qPochhammerInfinity (b * r ^ 2) (base r) *
        literalEvenPositiveTerm r a b k =
      evenPositiveTerm r a b k := by
  let n := k + 1
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (b * r ^ 2) (base r) hQ n
  have hcancel :
      qPochhammerInfinity (b * r ^ 2) (base r) /
          RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n =
        qPochhammerInfinity
          ((b * r ^ 2) * (base r) ^ n) (base r) := by
    apply (div_eq_iff (hEvenDen n)).2
    simpa [mul_comm] using hsplit
  rw [literalEvenPositiveTerm, evenPositiveTerm]
  change
    qPochhammerInfinity (b * r ^ 2) (base r) *
        (((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2)) /
          RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n) = _
  calc
    qPochhammerInfinity (b * r ^ 2) (base r) *
          (((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2)) /
            RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n) =
        ((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2)) *
          (qPochhammerInfinity (b * r ^ 2) (base r) /
            RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n) := by ring
    _ = ((a⁻¹) ^ (2 * n) * (base r) ^ (n ^ 2)) *
          qPochhammerInfinity
            ((b * r ^ 2) * (base r) ^ n) (base r) := by rw [hcancel]
    _ = _ := by rfl

private theorem literalEvenNegativeTerm_regular
    (r a b : ℂ) (hb : b ≠ 0) (n : ℕ) :
    literalEvenNegativeTerm r a b n = evenNegativeTerm r a b n := by
  have hpoly := evenParameterPolynomial b r (base r) hb n
  have hpoly' :
      b ^ n *
          RNotes.Upstream.finiteQPoch (r ^ 2 / b) (base r) n =
        PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
          b (-(r ^ 2)) (base r) n := by
    simpa [mul_comm] using hpoly
  rw [literalEvenNegativeTerm, evenNegativeTerm, ← hpoly']
  ring

private theorem literalOddPositiveSeries_regular
    (r a b : ℂ) (hQ : ‖base r‖ < 1)
    (hOddDen : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (b * base r) (base r) n ≠ 0) :
    qPochhammerInfinity (b * base r) (base r) *
        (a⁻¹ * r * literalOddPositiveSeries r a b) =
      oddPositiveSeries r a b := by
  rw [literalOddPositiveSeries, oddPositiveSeries,
    ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  exact literalOddPositiveTerm_regular r a b hQ hOddDen

private theorem literalOddNegativeSeries_regular
    (r a b : ℂ) (hb : b ≠ 0) :
    a⁻¹ * r * literalOddNegativeSeries r a b =
      oddNegativeSeries r a b := by
  rw [literalOddNegativeSeries, oddNegativeSeries, ← tsum_mul_left]
  apply tsum_congr
  exact literalOddNegativeTerm_regular r a b hb

private theorem literalEvenPositiveSeries_regular
    (r a b : ℂ) (hQ : ‖base r‖ < 1)
    (hEvenDen : ∀ n : ℕ,
      RNotes.Upstream.finiteQPoch (b * r ^ 2) (base r) n ≠ 0) :
    qPochhammerInfinity (b * r ^ 2) (base r) *
        literalEvenPositiveSeries r a b =
      evenPositiveSeries r a b := by
  rw [literalEvenPositiveSeries, evenPositiveSeries, ← tsum_mul_left]
  apply tsum_congr
  exact literalEvenPositiveTerm_regular r a b hQ hEvenDen

private theorem literalEvenNegativeSeries_regular
    (r a b : ℂ) (hb : b ≠ 0) :
    literalEvenNegativeSeries r a b = evenNegativeSeries r a b := by
  rw [literalEvenNegativeSeries, evenNegativeSeries]
  apply tsum_congr
  exact literalEvenNegativeTerm_regular r a b hb

theorem literalRight_eq_correctedRight
    (r a b : ℂ) (hQ : ‖base r‖ < 1)
    (hreg : LiteralRegular b r) :
    literalRight r a b = correctedRight r a b := by
  rcases hreg with ⟨hb, hOddDen, hEvenDen⟩
  have hOP := literalOddPositiveSeries_regular r a b hQ hOddDen
  have hON := literalOddNegativeSeries_regular r a b hb
  have hEP := literalEvenPositiveSeries_regular r a b hQ hEvenDen
  have hEN := literalEvenNegativeSeries_regular r a b hb
  unfold literalRight correctedRight
  simp only [mul_add]
  rw [hOP, hON, hEP, hEN]
  ring

theorem regularLocusIdentity (r a b : ℂ) (hr : chapterDomain r)
    (ha : a ≠ 0) (hreg : LiteralRegular b r) :
    literalStatement r a b := by
  have hcorrected := correctedIdentity r a b hr ha
  have hbridge :=
    literalRight_eq_correctedRight r a b (norm_base_lt_one r hr) hreg
  exact hcorrected.trans hbridge.symm

/-! ## Source-facing base and root notation -/

noncomputable def sourceEulerTermQ
    (q r a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * b ^ n * r ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q q n

noncomputable def sourceEulerSeriesQ (q r a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceEulerTermQ q r a b n

noncomputable def sourceLeftQ (q r a b : ℂ) : ℂ :=
  sourceThetaSeries r a * sourceEulerSeriesQ q r a b

noncomputable def sourceOddPositiveTermQ
    (q a b : ℂ) (n : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * n) * q ^ (n ^ 2 + n) /
    RNotes.Upstream.finiteQPoch (b * q) q n

noncomputable def sourceOddNegativeTermQ
    (q a b : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) * a ^ (2 * (k + 1)) * b ^ (k + 1) *
      q ^ RNotesQseries.triangular k *
    RNotes.Upstream.finiteQPoch (1 / b) q (k + 1)

noncomputable def sourceEvenPositiveTermQ
    (q r a b : ℂ) (k : ℕ) : ℂ :=
  (a⁻¹) ^ (2 * (k + 1)) * q ^ ((k + 1) ^ 2) /
    RNotes.Upstream.finiteQPoch (b * r ^ 2) q (k + 1)

noncomputable def sourceEvenNegativeTermQ
    (q r a b : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n) * b ^ n * r ^ (2 * n ^ 2) *
    RNotes.Upstream.finiteQPoch (r ^ 2 / b) q n

noncomputable def sourceOddPositiveSeriesQ (q a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceOddPositiveTermQ q a b n

noncomputable def sourceOddNegativeSeriesQ (q a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceOddNegativeTermQ q a b n

noncomputable def sourceEvenPositiveSeriesQ (q r a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceEvenPositiveTermQ q r a b n

noncomputable def sourceEvenNegativeSeriesQ (q r a b : ℂ) : ℂ :=
  ∑' n : ℕ, sourceEvenNegativeTermQ q r a b n

/-- The literal right side with the printed base `q` retained and one
coherent fourth root `r` supplying both fractional powers. -/
noncomputable def sourceRightQ (q r a b : ℂ) : ℂ :=
  qPochhammerInfinity (b * q) q *
      (a⁻¹ * r *
        (sourceOddPositiveSeriesQ q a b +
          sourceOddNegativeSeriesQ q a b)) +
    qPochhammerInfinity (b * r ^ 2) q *
      (sourceEvenPositiveSeriesQ q r a b +
        sourceEvenNegativeSeriesQ q r a b)

noncomputable def sourceStatement (q r a b : ℂ) : Prop :=
  sourceLeftQ q r a b = sourceRightQ q r a b

theorem sourceStatement_base_iff (r a b : ℂ) :
    sourceStatement (base r) r a b ↔ literalStatement r a b := by
  rfl

theorem chapterDomain_of_fourthRoot {q r : ℂ}
    (hq : ‖q‖ < 1) (hrq : r ^ 4 = q) : chapterDomain r := by
  rw [chapterDomain]
  have hpow : ‖r‖ ^ 4 < 1 := by
    calc
      ‖r‖ ^ 4 = ‖r ^ 4‖ := by rw [norm_pow]
      _ = ‖q‖ := by rw [hrq]
      _ < 1 := hq
  by_contra hnot
  have hge : (1 : ℝ) ≤ ‖r‖ := not_lt.mp hnot
  have hge4 : (1 : ℝ) ^ 4 ≤ ‖r‖ ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hge 4
  norm_num at hge4
  linarith

/-- The source variable and both fractional powers are coordinated by the
single algebraic choice `r^4=q`; no principal-root convention is asserted. -/
theorem relationToSource (q r a b : ℂ) (hq : ‖q‖ < 1)
    (hrq : r ^ 4 = q) (ha : a ≠ 0) (hreg : LiteralRegular b r) :
    sourceStatement q r a b := by
  have hr := chapterDomain_of_fourthRoot hq hrq
  have hlocal := regularLocusIdentity r a b hr ha hreg
  rw [← hrq]
  exact (sourceStatement_base_iff r a b).2 hlocal

end RNotes.PartII.Chapter03.Entry_3_6_3


