-- Prove2me | Definitions.hex_11.hex_eb.Def_RNotes_PartII_Chapter01_Entry_1_5_2
-- name    : RNotes_PartII_Chapter01_Entry_1_5_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:56:26.11211+00:00
-- url     : https://prove2.me/theorems/11eb4db9-08ff-5143-8b38-22a79372c181
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_5_2
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_5_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 41 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_5_2 of the rnote repository at 163a232e.

import Definitions.hex_1e.hex_80.Def_RNotes_PartII_Chapter01_Entry_1_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.2

Andrews--Berndt, Part II, Entry 1.5.2, printed page 23 (one-based chapter
PDF page 19), states, for arbitrary complex `a`,

    ∑ n≥0 a^(2n) q^(4n²)/(q⁴;q⁴)_n
      = (a*q;q²)∞ ∑ n≥0 a^n q^(n²)
          / ((q²;q²)_n (a*q;q²)_n).

The finite `(a*q;q²)_n` denominator can vanish on the printed parameter
domain.  We cancel it against the outside product and prove the resulting
continuation by the book's limiting double-series mechanism.  Regrouping the
double series uses the finite Rogers--Szegő evaluation

    ∑ k=0..N (-1)^k [N choose k]_Q
      = 0                         if N is odd,
      = (Q;Q²)_(N/2)             if N is even.

This file proves that finite identity from Gaussian Pascal recurrence and
product form before applying it to the analytic series.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_2

open RNotes
open scoped BigOperators

/-! ## The alternating Gaussian sum -/

/-- The Rogers--Szegő polynomial at `-1`. -/
noncomputable def alternatingGaussianSum (Q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k

/-- A factor relation between adjacent Gaussian rows. -/
theorem gaussianBinomial_factor_relation (Q : ℂ) (r j : ℕ)
    (hQ : ‖Q‖ < 1) (hj : j ≤ r) :
    (1 - Q ^ (r + 1 - j)) *
        RNotes.Upstream.gaussianBinomial Q (r + 1) j =
      (1 - Q ^ (r + 1)) *
        RNotes.Upstream.gaussianBinomial Q r j := by
  have hDj := finiteEulerPochhammer_ne_zero Q hQ j
  have hDtail := finiteEulerPochhammer_ne_zero Q hQ (r - j)
  have hC :
      RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j) ≠ 0 :=
    mul_ne_zero hDj hDtail
  have hgaussSuccRaw :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
      Q (r + 1) j (by omega)
  have hgaussRaw :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer Q r j hj
  have hgaussSucc :
      RNotes.Upstream.gaussianBinomial Q (r + 1) j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) =
        RNotes.Upstream.finiteQPoch Q Q (r + 1) := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      hgaussSuccRaw
  have hgauss :
      RNotes.Upstream.gaussianBinomial Q r j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j) =
        RNotes.Upstream.finiteQPoch Q Q r := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgaussRaw
  have htail :
      RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) =
        RNotes.Upstream.finiteQPoch Q Q (r - j) *
          (1 - Q ^ (r + 1 - j)) := by
    rw [show r + 1 - j = (r - j) + 1 by omega,
      RNotes.Upstream.finiteQPoch_succ, pow_succ]
    ring
  have htotal :
      RNotes.Upstream.finiteQPoch Q Q (r + 1) =
        RNotes.Upstream.finiteQPoch Q Q r *
          (1 - Q ^ (r + 1)) := by
    rw [RNotes.Upstream.finiteQPoch_succ, pow_succ]
    ring
  apply mul_left_cancel₀ hC
  calc
    (RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j)) *
        ((1 - Q ^ (r + 1 - j)) *
          RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
      RNotes.Upstream.gaussianBinomial Q (r + 1) j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) := by
      rw [htail]
      ring
    _ = RNotes.Upstream.finiteQPoch Q Q (r + 1) := hgaussSucc
    _ = RNotes.Upstream.finiteQPoch Q Q r *
          (1 - Q ^ (r + 1)) := htotal
    _ = (RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j)) *
        ((1 - Q ^ (r + 1)) *
          RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [← hgauss]
      ring

/-- The coefficient form of the Rogers--Szegő three-term recurrence. -/
theorem gaussianBinomial_two_step (Q : ℂ) (r j : ℕ)
    (hQ : ‖Q‖ < 1) (hj : j ≤ r + 1) :
    RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1) =
      RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
        RNotes.Upstream.gaussianBinomial Q (r + 1) j -
          (1 - Q ^ (r + 1)) *
            RNotes.Upstream.gaussianBinomial Q r j := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
  · simp [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
  · have hjr : j ≤ r := Nat.le_of_lt_succ hjlt
    rw [Entry_1_5_1.gaussianBinomial_succ_succ Q (r + 1) j]
    have hfactor := gaussianBinomial_factor_relation Q r j hQ hjr
    linear_combination -hfactor

/-- Adding the zero-index term to the shifted alternating sum recovers the
preceding row. -/
theorem one_add_shifted_alternating_sum (Q : ℂ) (n : ℕ) :
    1 + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) *
          RNotes.Upstream.gaussianBinomial Q n (k + 1) =
      alternatingGaussianSum Q n := by
  let f : ℕ → ℂ := fun k =>
    (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k
  calc
    1 + ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial Q n (k + 1) =
        1 + ∑ k ∈ Finset.range n, f (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [f,
        RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
    _ = ∑ k ∈ Finset.range (n + 1), f k := by
      rw [Finset.sum_range_succ']
      simp [f]
      ring
    _ = alternatingGaussianSum Q n := by rfl

/-- Extending a row by one zero term does not change its alternating sum. -/
theorem extended_alternating_sum (Q : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2),
        (-1 : ℂ) ^ k *
          RNotes.Upstream.gaussianBinomial Q n k) =
      alternatingGaussianSum Q n := by
  rw [Finset.sum_range_succ]
  simp [alternatingGaussianSum,
    RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]

/-- At `x=-1`, the Rogers--Szegő recurrence skips one row. -/
theorem alternatingGaussianSum_two_step (Q : ℂ) (r : ℕ)
    (hQ : ‖Q‖ < 1) :
    alternatingGaussianSum Q (r + 2) =
      (1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
  have hrewrite :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1)) =
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [gaussianBinomial_two_step Q r j hQ
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hfirst :
      1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) =
        alternatingGaussianSum Q (r + 1) :=
    one_add_shifted_alternating_sum Q (r + 1)
  have hsecond :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
        -alternatingGaussianSum Q (r + 1) := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
          ∑ j ∈ Finset.range (r + 2),
            -((-1 : ℂ) ^ j *
              RNotes.Upstream.gaussianBinomial Q (r + 1) j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = -alternatingGaussianSum Q (r + 1) := by
        rw [Finset.sum_neg_distrib, alternatingGaussianSum]
  have hthird :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j)) =
        -(1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j)) =
          -(1 - Q ^ (r + 1)) *
            ∑ j ∈ Finset.range (r + 2),
              (-1 : ℂ) ^ j *
                RNotes.Upstream.gaussianBinomial Q r j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = -(1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
        rw [extended_alternating_sum]
  have hsum :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) =
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1)) +
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j) := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) =
          ∑ j ∈ Finset.range (r + 2),
            (((-1 : ℂ) ^ (j + 1) *
                RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              (-1 : ℂ) ^ (j + 1) *
                RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
              (-1 : ℂ) ^ (j + 1) *
                ((1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  calc
    alternatingGaussianSum Q (r + 2) =
        1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1) := by
      rw [alternatingGaussianSum, Finset.sum_range_succ']
      simp
      ring
    _ = 1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [hrewrite]
    _ = (1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1)) +
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [hsum]
      ring
    _ = (1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
      rw [hfirst, hsecond, hthird]
      ring

/-- The alternating Gaussian sum is zero in odd degree and the odd-factor
finite product in even degree. -/
theorem alternatingGaussianSum_even_odd (Q : ℂ) (n : ℕ)
    (hQ : ‖Q‖ < 1) :
    alternatingGaussianSum Q (2 * n) =
        RNotes.Upstream.finiteQPoch Q (Q ^ 2) n ∧
      alternatingGaussianSum Q (2 * n + 1) = 0 := by
  induction n with
  | zero =>
      simp [alternatingGaussianSum, Finset.sum_range_succ]
  | succ n ih =>
      constructor
      · rw [show 2 * (n + 1) = 2 * n + 2 by omega,
          alternatingGaussianSum_two_step Q (2 * n) hQ, ih.1,
          RNotes.Upstream.finiteQPoch_succ]
        have hpow : Q ^ (2 * n + 1) = Q * (Q ^ 2) ^ n := by
          rw [pow_succ, ← pow_mul]
          ring
        rw [hpow]
        ring
      · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
          alternatingGaussianSum_two_step Q (2 * n + 1) hQ, ih.2,
          mul_zero]

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Regularity of the finite denominator in the printed right-hand series. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0

/-- The left summand in Entry 1.5.2. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (2 * n) * q ^ (4 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- The left series in the entry. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The quotient summand printed on the right-hand side. -/
noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n)

/-- The quotient series printed on the right-hand side. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- The equality exactly as displayed by the source. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    qPochhammerInfinity (a * q) (q ^ 2) * literalRightSeries a q

/-- Cancelling the finite denominator against the outside product leaves a
shifted infinite-product tail. -/
noncomputable def extendedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q * (q ^ 2) ^ n) (q ^ 2) *
    a ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The denominator-free continuation of the printed right-hand side. -/
noncomputable def extendedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedRightTerm a q n

/-- The analytic identity after cancellation of the removable finite
denominators. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  leftSeries a q = extendedRightSeries a q

/-! ## Source-domain failure -/

/-- The source permits a zero finite denominator.  At `q=1/2` and `a=2`,
the first factor of `(a*q;q²)_1` is zero. -/
theorem chapterDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro hden
    have hbad := hden 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Finite convolution -/

/-- The signed finite convolution obtained on a total-degree
antidiagonal. -/
noncomputable def finiteConvolution (Q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k /
      (RNotes.Upstream.finiteQPoch Q Q k *
        RNotes.Upstream.finiteQPoch Q Q (n - k))

/-- A convolution summand is an alternating Gaussian coefficient divided by
the common finite Euler product. -/
theorem finiteConvolutionTerm_eq_gaussian (Q : ℂ) (n k : ℕ)
    (hQ : ‖Q‖ < 1) (hk : k ≤ n) :
    (-1 : ℂ) ^ k /
        (RNotes.Upstream.finiteQPoch Q Q k *
          RNotes.Upstream.finiteQPoch Q Q (n - k)) =
      (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k /
        RNotes.Upstream.finiteQPoch Q Q n := by
  have hkden := finiteEulerPochhammer_ne_zero Q hQ k
  have hrest := finiteEulerPochhammer_ne_zero Q hQ (n - k)
  have hnden := finiteEulerPochhammer_ne_zero Q hQ n
  have hgauss :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer Q n k hk
  have hgauss' :
      RNotes.Upstream.gaussianBinomial Q n k *
          RNotes.Upstream.finiteQPoch Q Q k *
          RNotes.Upstream.finiteQPoch Q Q (n - k) =
        RNotes.Upstream.finiteQPoch Q Q n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hbase :
      1 /
          (RNotes.Upstream.finiteQPoch Q Q k *
            RNotes.Upstream.finiteQPoch Q Q (n - k)) =
        RNotes.Upstream.gaussianBinomial Q n k /
          RNotes.Upstream.finiteQPoch Q Q n := by
    field_simp [hkden, hrest, hnden]
    linear_combination -hgauss'
  calc
    (-1 : ℂ) ^ k /
          (RNotes.Upstream.finiteQPoch Q Q k *
            RNotes.Upstream.finiteQPoch Q Q (n - k)) =
        (-1 : ℂ) ^ k *
          (1 /
            (RNotes.Upstream.finiteQPoch Q Q k *
              RNotes.Upstream.finiteQPoch Q Q (n - k))) := by ring
    _ = (-1 : ℂ) ^ k *
          (RNotes.Upstream.gaussianBinomial Q n k /
            RNotes.Upstream.finiteQPoch Q Q n) := by rw [hbase]
    _ = (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k /
          RNotes.Upstream.finiteQPoch Q Q n := by ring

/-- The finite convolution is the alternating Gaussian sum divided by the
row's common Euler product. -/
theorem finiteConvolution_eq_alternatingGaussianSum (Q : ℂ) (n : ℕ)
    (hQ : ‖Q‖ < 1) :
    finiteConvolution Q n =
      alternatingGaussianSum Q n /
        RNotes.Upstream.finiteQPoch Q Q n := by
  rw [finiteConvolution, alternatingGaussianSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  exact finiteConvolutionTerm_eq_gaussian Q n k hQ
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- In even degree, the alternating convolution leaves one base-`Q²`
Euler denominator. -/
theorem finiteConvolution_even (Q : ℂ) (n : ℕ) (hQ : ‖Q‖ < 1) :
    finiteConvolution Q (2 * n) =
      1 / RNotes.Upstream.finiteQPoch (Q ^ 2) (Q ^ 2) n := by
  have hQ2 := Entry_1_4_14.norm_q_sq_lt_one Q hQ
  have htotal := finiteEulerPochhammer_ne_zero Q hQ (2 * n)
  have heven := finiteEulerPochhammer_ne_zero (Q ^ 2) hQ2 n
  have hsplit :
      RNotes.Upstream.finiteQPoch Q Q (2 * n) =
        RNotes.Upstream.finiteQPoch Q (Q ^ 2) n *
          RNotes.Upstream.finiteQPoch (Q ^ 2) (Q ^ 2) n := by
    simpa [pow_two] using Entry_1_4_6.finitePoch_even_odd Q Q n
  have hodd : RNotes.Upstream.finiteQPoch Q (Q ^ 2) n ≠ 0 := by
    intro hz
    rw [hsplit, hz, zero_mul] at htotal
    exact htotal rfl
  rw [finiteConvolution_eq_alternatingGaussianSum Q (2 * n) hQ,
    (alternatingGaussianSum_even_odd Q n hQ).1, hsplit]
  field_simp [hodd, heven]

/-- In odd degree, the alternating convolution vanishes. -/
theorem finiteConvolution_odd (Q : ℂ) (n : ℕ) (hQ : ‖Q‖ < 1) :
    finiteConvolution Q (2 * n + 1) = 0 := by
  rw [finiteConvolution_eq_alternatingGaussianSum Q (2 * n + 1) hQ,
    (alternatingGaussianSum_even_odd Q n hQ).2, zero_div]

/-! ## The common double series -/

/-- The common double-series kernel arising from the source's limiting
specialization of the q-binomial theorem. -/
noncomputable def doubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  Entry_1_5_1.squareTerm a q n *
    Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) m *
      (q ^ 2) ^ (n * m)

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsquare := Entry_1_5_1.squareTerm_summable a q hq
  have heuler :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) (-a / q) hq2
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_5_1.squareTerm a q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) p.2‖) :=
    hsquare.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (Entry_1_5_1.squareTerm a q n))
        (norm_nonneg
          (Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) m))))

/-! ### Row evaluation -/

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a q : ℂ) (n m : ℕ) :
    doubleTerm a q n m =
      Entry_1_5_1.squareTerm a q n *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) ((-a / q) * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product formula evaluates a row as the shifted product in the
continued right-hand expression. -/
theorem row_eq (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' m : ℕ, doubleTerm a q n m) =
      Entry_1_5_1.squareTerm a q n *
        qPochhammerInfinity
          (a * q * (q ^ 2) ^ n) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  calc
    (∑' m : ℕ, doubleTerm a q n m) =
        ∑' m : ℕ, Entry_1_5_1.squareTerm a q n *
          Entry_1_4_6.eulerParameterTerm
            (q ^ 2) ((-a / q) * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a q n)
    _ = Entry_1_5_1.squareTerm a q n *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((-a / q) * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_5_1.squareTerm a q n *
          qPochhammerInfinity
            (-((-a / q) * (q ^ 2) ^ n) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((-a / q) * (q ^ 2) ^ n) hq2]
    _ = Entry_1_5_1.squareTerm a q n *
          qPochhammerInfinity
            (a * q * (q ^ 2) ^ n) (q ^ 2) := by
      congr 2
      field_simp [hq0]

/-- A row is the corresponding term of the denominator-free continued
right-hand expression. -/
theorem extendedRightTerm_eq_row (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    extendedRightTerm a q n = ∑' m : ℕ, doubleTerm a q n m := by
  rw [row_eq a q n hq hq0]
  unfold extendedRightTerm Entry_1_5_1.squareTerm
  ring

/-! ### Total-degree regrouping -/

/-- On an antidiagonal, the double kernel separates into a homogeneous
monomial and the signed finite convolution coefficient. -/
theorem doubleTerm_totalDegree (a q : ℂ) (n m k : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (hdegree : n + m = k) :
    doubleTerm a q n m =
      a ^ k * q ^ (k ^ 2) *
        ((-1 : ℂ) ^ m /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)) := by
  subst k
  unfold doubleTerm Entry_1_5_1.squareTerm
    Entry_1_4_6.eulerParameterTerm
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hdenn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenm := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular m =
        q ^ (m ^ 2 + m) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcross :
      (q ^ 2) ^ (n * m) = q ^ (2 * (n * m)) := by
    rw [← pow_mul]
  rw [htri, hcross, div_pow]
  field_simp [hq0, hdenn, hdenm]
  ring_nf

/-- The sum on one antidiagonal is its homogeneous monomial times the finite
alternating convolution. -/
theorem antidiagonalSum_eq_finiteConvolution (a q : ℂ) (k : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
      a ^ k * q ^ (k ^ 2) * finiteConvolution (q ^ 2) k := by
  have hreflect :
      (∑ n ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
        finiteConvolution (q ^ 2) k := by
    let f : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))
    calc
      (∑ n ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
          ∑ n ∈ Finset.range (k + 1), f (k - n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnk : n ≤ k :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        simp only [f, Nat.sub_sub_self hnk]
        rw [mul_comm]
      _ = ∑ n ∈ Finset.range (k + 1), f n := by
        simpa using Finset.sum_range_reflect f (k + 1)
      _ = finiteConvolution (q ^ 2) k := by rfl
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          a ^ k * q ^ (k ^ 2) *
            ((-1 : ℂ) ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a q p.1 p.2 k hq hq0
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = a ^ k * q ^ (k ^ 2) *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            (-1 : ℂ) ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      rw [Finset.mul_sum]
    _ = a ^ k * q ^ (k ^ 2) * finiteConvolution (q ^ 2) k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hreflect]

/-- An even antidiagonal is exactly one term of the source's left series. -/
theorem evenAntidiagonalSum_eq_leftTerm (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n),
        doubleTerm a q p.1 p.2) = leftTerm a q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  rw [antidiagonalSum_eq_finiteConvolution a q (2 * n) hq hq0,
    finiteConvolution_even (q ^ 2) n hq2]
  unfold leftTerm
  have hpow : q ^ ((2 * n) ^ 2) = q ^ (4 * n ^ 2) := by
    congr 1
    ring
  rw [hpow]
  ring_nf

/-- Every odd antidiagonal vanishes. -/
theorem oddAntidiagonalSum_eq_zero (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n + 1),
        doubleTerm a q p.1 p.2) = 0 := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  rw [antidiagonalSum_eq_finiteConvolution a q (2 * n + 1) hq hq0,
    finiteConvolution_odd (q ^ 2) n hq2, mul_zero]

/-- Regrouping the absolutely summable double series by antidiagonals and
then by parity gives the source's left series. -/
theorem doubleSeries_eq_leftSeries (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) = leftSeries a q := by
  have hdouble := doubleTerm_summable a q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  let A : ℕ → ℂ := fun k =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2
  have houterTsum : Summable (fun k : ℕ =>
      ∑' p : Finset.HasAntidiagonal.antidiagonal k,
        doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) := by
    exact hsigma.sigma' fun _ => (hasSum_fintype _).summable
  have hA : Summable A := by
    apply houterTsum.congr
    intro k
    simp only [A]
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
      (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
  have heven : Summable (fun n : ℕ => A (2 * n)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun n : ℕ => A (2 * n + 1)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hparity := tsum_even_add_odd (f := A) heven hodd
  calc
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, A k := by
      apply tsum_congr
      intro k
      simp only [A]
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
    _ = (∑' n : ℕ, A (2 * n)) + ∑' n : ℕ, A (2 * n + 1) :=
      hparity.symm
    _ = (∑' n : ℕ, leftTerm a q n) + ∑' _n : ℕ, (0 : ℂ) := by
      rw [tsum_congr fun n => evenAntidiagonalSum_eq_leftTerm a q n hq hq0,
        tsum_congr fun n => oddAntidiagonalSum_eq_zero a q n hq hq0]
    _ = leftSeries a q := by simp [leftSeries]

/-! ## Assembly of the corrected identity -/

/-- Every positive-index left summand vanishes at the zero base. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index continued right summand vanishes at the zero
base. -/
theorem extendedRightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    extendedRightTerm a 0 (n + 1) = 0 := by
  simp [extendedRightTerm]

/-- The left series has value one at the zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The continued right series has value one at the zero base. -/
@[simp] theorem extendedRightSeries_q_zero (a : ℂ) :
    extendedRightSeries a 0 = 1 := by
  rw [extendedRightSeries, tsum_eq_single 0]
  · simp [extendedRightTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedRightTerm_q_zero_succ a n

/-- Row evaluation and total-degree regrouping of the common absolutely
summable double series prove the denominator-free version of Entry 1.5.2. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [correctedStatement]
  · have hdouble := doubleTerm_summable a q hq
    have hiter :
        HasSum (fun n : ℕ => ∑' m : ℕ, doubleTerm a q n m)
          (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) := by
      exact hdouble.hasSum.prod_fiberwise fun n =>
        (hdouble.prod_factor n).hasSum
    rw [correctedStatement, extendedRightSeries]
    calc
      leftSeries a q =
          ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 :=
        (doubleSeries_eq_leftSeries a q hq hq0).symm
      _ = ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q n m :=
        hiter.tsum_eq.symm
      _ = ∑' n : ℕ, extendedRightTerm a q n := by
        exact tsum_congr fun n =>
          (extendedRightTerm_eq_row a q n hq hq0).symm

/-! ## Bridges back to the printed quotient -/

/-- The outside product cancels every regular finite denominator. -/
theorem product_mul_literalRightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) (q ^ 2) * literalRightSeries a q =
      extendedRightSeries a q := by
  rw [literalRightSeries, extendedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenn := hden n
  rw [hsplit]
  unfold literalRightTerm extendedRightTerm
  field_simp [hdenn, hEuler]

/-- On the regular locus, the corrected identity is exactly the quotient
identity printed in Entry 1.5.2. -/
theorem regularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  rw [correctedStatement] at hcorrected
  rw [literalStatement, product_mul_literalRightSeries a q hq hden]
  exact hcorrected

/-- Finite-prefix cancellation states the exact relation between the
source's displayed expression and its denominator-free continuation. -/
theorem relationToSource (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) (q ^ 2) * literalRightSeries a q =
      extendedRightSeries a q :=
  product_mul_literalRightSeries a q hq hden

end RNotes.PartII.Chapter01.Entry_1_5_2


