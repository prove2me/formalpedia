-- Prove2me | Definitions.hex_13.hex_dc.Def_RNotes_PartII_Chapter01_Entry_1_6_2
-- name    : RNotes_PartII_Chapter01_Entry_1_6_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:04:17.141743+00:00
-- url     : https://prove2.me/theorems/13dc38c3-3225-5abb-bb78-7ca69e4cc8fe
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_2
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_2 of the rnote repository at 163a232e.

import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.2

Andrews--Berndt, Part II, Entry 1.6.2, printed page 25 (one-based chapter
PDF page 21), states, for arbitrary complex `a`,

    ∑ n≥0 a^n q^(n²)
      = 1 + ∑ n≥1 (-q;q)_(n-1) a^n q^(n(n+1)/2)
          / (-a*q²;q²)_n.

The finite denominator can vanish on the printed domain.  We therefore
multiply the identity by `(-a*q²;q²)∞` and cancel every finite prefix.
The resulting continuation is proved by a new elementary q-difference
argument: subtracting the same continued series at `a*q²` produces an
explicit telescoping certificate.  Iteration along the orbit `a*q^(2N)` and
quadratic decay then give the identity for every complex `a`.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_2

open RNotes
open Filter
open scoped Topology BigOperators

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Nonvanishing of the finite denominator family printed on the right. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0

/-- The square-exponent summand on the left. -/
noncomputable def squareTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2)

/-- The source-left partial-theta series. -/
noncomputable def squareSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, squareTerm a q n

/-- The right summand as printed, with the isolated constant represented by
the zero index. -/
noncomputable def literalRightTerm (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      RNotes.Upstream.finiteQPoch (-q) q n * a ^ (n + 1) *
          q ^ RNotesQseries.triangular (n + 1) /
        RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) (n + 1)

/-- The complete printed right series. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- Entry 1.6.2 in literal quotient notation. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  squareSeries a q = literalRightSeries a q

/-- After multiplying by the global product, a positive quotient summand
becomes its shifted infinite-product tail. -/
noncomputable def continuedTerm (a q : ℂ) : ℕ → ℂ
  | 0 => qPochhammerInfinity (-a * q ^ 2) (q ^ 2)
  | n + 1 =>
      RNotes.Upstream.finiteQPoch (-q) q n * a ^ (n + 1) *
        q ^ RNotesQseries.triangular (n + 1) *
          qPochhammerInfinity
            ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2)

/-- The denominator-free continuation of the product-multiplied right side. -/
noncomputable def continuedSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedTerm a q n

/-- The corrected, everywhere-defined identity. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2) * squareSeries a q =
    continuedSeries a q

/-- The printed arbitrary-`a` domain permits a zero denominator: at
`q=1/2, a=-4`, the first factor is zero. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-4, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Absolute convergence -/

/-- Quadratic q-decay makes the left series summable for every `a`. -/
theorem squareTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (squareTerm a q) := by
  have hmajor := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  apply hmajor.of_norm_bounded
  intro n
  rw [squareTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (Entry_1_4_6.norm_sqPower_le_triangularPower q hq n)
    (pow_nonneg (norm_nonneg a) n)

/-- Finite `(-q;q)_n` prefixes are uniformly bounded. -/
theorem exists_negFinite_norm_bound (q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖RNotes.Upstream.finiteQPoch (-q) q n‖ ≤ C := by
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg (RNotes.Upstream.finiteQPoch (-q) q 0)).trans (hC 0)

/-- The shifted product tails occurring in all positive continued terms are
uniformly bounded. -/
theorem exists_shiftedProduct_norm_bound (a q : ℂ)
    (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖qPochhammerInfinity
        ((-a * q ^ 2) * (q ^ 2) ^ n) (q ^ 2)‖ ≤ C := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have ht := tendsto_qPochhammerInfinity_parameter_qpow
    (-a * q ^ 2) (q ^ 2) hq2
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨C, ?_, ?_⟩
  · exact (norm_nonneg
      (qPochhammerInfinity (-a * q ^ 2) (q ^ 2))).trans
        (hC _ ⟨0, by simp⟩)
  · intro n
    exact hC _ ⟨n, rfl⟩

/-- The continued right series is absolutely summable. -/
theorem continuedTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (continuedTerm a q) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_negFinite_norm_bound q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_shiftedProduct_norm_bound a q hq
  have hbase := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  have hshift : Summable (fun n : ℕ =>
      ‖a‖ ^ (n + 1) *
        ‖q‖ ^ RNotesQseries.triangular (n + 1)) := by
    simpa [Function.comp_def, norm_pow] using
      hbase.comp_injective Nat.succ_injective
  have hmajor : Summable (fun n : ℕ =>
      (C₁ * C₂) *
        (‖a‖ ^ (n + 1) *
          ‖q‖ ^ RNotesQseries.triangular (n + 1))) :=
    hshift.mul_left (C₁ * C₂)
  have htail : Summable (fun n : ℕ => continuedTerm a q (n + 1)) := by
    apply hmajor.of_norm_bounded
    intro n
    simp only [continuedTerm, norm_mul, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (-q) q n‖ * ‖a‖ ^ (n + 1) *
            ‖q‖ ^ RNotesQseries.triangular (n + 1) *
            ‖qPochhammerInfinity
              ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2)‖ ≤
          C₁ * ‖a‖ ^ (n + 1) *
            ‖q‖ ^ RNotesQseries.triangular (n + 1) * C₂ := by
        gcongr
        · exact hC₁ n
        · exact hC₂ (n + 1)
      _ = (C₁ * C₂) *
            (‖a‖ ^ (n + 1) *
              ‖q‖ ^ RNotesQseries.triangular (n + 1)) := by ring
  exact (summable_nat_add_iff (f := continuedTerm a q) 1).1
    (by simpa [Nat.add_comm] using htail)

/-! ## An elementary telescoping certificate -/

/-- Splitting off the first factor of a shifted `q²`-product.  This is the
local product identity that makes the certificate telescope. -/
theorem shiftedProduct_succ (a q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity
        ((-a * q ^ 2) * (q ^ 2) ^ n) (q ^ 2) =
      (1 + a * q ^ (2 * n + 2)) *
        qPochhammerInfinity
          ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2) := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    ((-a * q ^ 2) * (q ^ 2) ^ n) (q ^ 2)
      (Entry_1_4_14.norm_q_sq_lt_one q hq) 1
  calc
    qPochhammerInfinity
          ((-a * q ^ 2) * (q ^ 2) ^ n) (q ^ 2) =
        RNotes.Upstream.finiteQPoch
            ((-a * q ^ 2) * (q ^ 2) ^ n) (q ^ 2) 1 *
          qPochhammerInfinity
            (((-a * q ^ 2) * (q ^ 2) ^ n) * (q ^ 2) ^ 1)
              (q ^ 2) := hsplit
    _ = (1 + a * q ^ (2 * n + 2)) *
          qPochhammerInfinity
            ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2) := by
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one]
      simp only [one_mul, mul_one]
      have hfactor :
          1 - (-a * q ^ 2) * (q ^ 2) ^ n =
            1 + a * q ^ (2 * n + 2) := by ring
      have hargument :
          ((-a * q ^ 2) * (q ^ 2) ^ n) * (q ^ 2) =
            (-a * q ^ 2) * (q ^ 2) ^ (n + 1) := by
        rw [pow_succ (q ^ 2) n]
        ac_rfl
      rw [hfactor, hargument]

/-- The explicit Gosper-style certificate.  Its first two values vanish;
from the second positive index onward it is a single finite prefix, a
monomial, and a shifted infinite-product tail. -/
noncomputable def certificate (a q : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
      -RNotes.Upstream.finiteQPoch (-q) q n * a ^ (n + 2) *
        q ^ RNotesQseries.triangular (n + 2) *
          qPochhammerInfinity
            ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2)

/-- The positive-index q-difference is exactly the forward difference of
the explicit certificate. -/
theorem continuedDifference_eq_certificate (a q : ℂ) (hq : chapterDomain q)
    (n : ℕ) :
    continuedTerm a q (n + 1) -
        a * q * (1 + a * q ^ 2) * continuedTerm (a * q ^ 2) q n =
      certificate a q (n + 2) - certificate a q (n + 1) := by
  cases n with
  | zero =>
      simp only [continuedTerm, certificate, RNotes.Upstream.finiteQPoch_zero,
        RNotesQseries.triangular_succ, RNotesQseries.triangular_zero]
      ring
  | succ n =>
      have htail := shiftedProduct_succ a q (n + 1) hq
      have htri₁ := RNotesQseries.triangular_succ n
      have htri₂ : RNotesQseries.triangular (n + 2) =
          RNotesQseries.triangular (n + 1) + (n + 2) := by
        simpa [Nat.add_assoc] using
          RNotesQseries.triangular_succ (n + 1)
      have htri₃ : RNotesQseries.triangular (n + 3) =
          RNotesQseries.triangular (n + 2) + (n + 3) := by
        simpa [Nat.add_assoc] using
          RNotesQseries.triangular_succ (n + 2)
      simp only [continuedTerm, certificate]
      rw [RNotes.Upstream.finiteQPoch_succ, htri₃, htri₂, htri₁]
      rw [htail]
      simp only [pow_add]
      ring

/-- The certificate series is absolutely summable; quadratic q-decay
dominates both its finite prefix and its shifted infinite-product tail. -/
theorem certificate_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (certificate a q) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_negFinite_norm_bound q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_shiftedProduct_norm_bound a q hq
  have hbase := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  have hshift : Summable (fun n : ℕ =>
      ‖a‖ ^ (n + 2) *
        ‖q‖ ^ RNotesQseries.triangular (n + 2)) := by
    simpa [Function.comp_def, norm_pow] using
      hbase.comp_injective (by
        intro m n h
        change m + 2 = n + 2 at h
        exact Nat.add_right_cancel h)
  have hmajor : Summable (fun n : ℕ =>
      (C₁ * C₂) *
        (‖a‖ ^ (n + 2) *
          ‖q‖ ^ RNotesQseries.triangular (n + 2))) :=
    hshift.mul_left (C₁ * C₂)
  have htail : Summable (fun n : ℕ => certificate a q (n + 2)) := by
    apply hmajor.of_norm_bounded
    intro n
    simp only [certificate, norm_mul, norm_neg, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (-q) q n‖ * ‖a‖ ^ (n + 2) *
            ‖q‖ ^ RNotesQseries.triangular (n + 2) *
            ‖qPochhammerInfinity
              ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2)‖ ≤
          C₁ * ‖a‖ ^ (n + 2) *
            ‖q‖ ^ RNotesQseries.triangular (n + 2) * C₂ := by
        gcongr
        · exact hC₁ n
        · exact hC₂ (n + 1)
      _ = (C₁ * C₂) *
            (‖a‖ ^ (n + 2) *
              ‖q‖ ^ RNotesQseries.triangular (n + 2)) := by ring
  exact (summable_nat_add_iff (f := certificate a q) 2).1
    (by simpa [Nat.add_comm] using htail)

/-- Summing the forward certificate differences gives zero. -/
theorem tsum_certificate_difference (a q : ℂ) (hq : chapterDomain q) :
    (∑' n : ℕ, (certificate a q (n + 2) -
      certificate a q (n + 1))) = 0 := by
  have hcert := certificate_summable a q hq
  have hshift₁ : Summable (fun n : ℕ => certificate a q (n + 1)) := by
    simpa [Function.comp_def] using
      hcert.comp_injective Nat.succ_injective
  have hshift₂ : Summable (fun n : ℕ => certificate a q (n + 2)) := by
    simpa [Function.comp_def] using
      hcert.comp_injective (by
        intro m n h
        change m + 2 = n + 2 at h
        exact Nat.add_right_cancel h)
  calc
    (∑' n : ℕ, (certificate a q (n + 2) -
          certificate a q (n + 1))) =
        (∑' n : ℕ, certificate a q (n + 2)) -
          ∑' n : ℕ, certificate a q (n + 1) :=
      hshift₂.tsum_sub hshift₁
    _ = 0 := by
      rw [hshift₁.tsum_eq_zero_add]
      simp [certificate]

/-- The continued right side obeys the elementary q-difference equation

`H(a) = (-a*q²;q²)∞ + a*q*(1+a*q²)*H(a*q²)`.
-/
theorem continuedSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    continuedSeries a q =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) +
        a * q * (1 + a * q ^ 2) * continuedSeries (a * q ^ 2) q := by
  have ha := continuedTerm_summable a q hq
  have haTail : Summable (fun n : ℕ => continuedTerm a q (n + 1)) := by
    simpa [Function.comp_def] using ha.comp_injective Nat.succ_injective
  have haq := continuedTerm_summable (a * q ^ 2) q hq
  have hscaled := haq.mul_left (a * q * (1 + a * q ^ 2))
  have hzero :
      (∑' n : ℕ, (continuedTerm a q (n + 1) -
        a * q * (1 + a * q ^ 2) * continuedTerm (a * q ^ 2) q n)) = 0 := by
    calc
      (∑' n : ℕ, (continuedTerm a q (n + 1) -
          a * q * (1 + a * q ^ 2) * continuedTerm (a * q ^ 2) q n)) =
          ∑' n : ℕ, (certificate a q (n + 2) -
            certificate a q (n + 1)) :=
        tsum_congr (continuedDifference_eq_certificate a q hq)
      _ = 0 := tsum_certificate_difference a q hq
  have htailEq :
      (∑' n : ℕ, continuedTerm a q (n + 1)) =
        a * q * (1 + a * q ^ 2) * continuedSeries (a * q ^ 2) q := by
    rw [haTail.tsum_sub hscaled, tsum_mul_left] at hzero
    exact sub_eq_zero.mp hzero
  rw [continuedSeries, ha.tsum_eq_zero_add, htailEq]
  rfl

/-! ## The matching q-difference equation on the left -/

/-- Shifting the square-exponent summand isolates a factor `a*q`. -/
theorem squareTerm_succ (a q : ℂ) (n : ℕ) :
    squareTerm a q (n + 1) =
      a * q * squareTerm (a * q ^ 2) q n := by
  have hsquare : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  rw [squareTerm, squareTerm, hsquare, pow_add]
  ring

/-- The partial-theta series satisfies `F(a)=1+a*q*F(a*q²)`. -/
theorem squareSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    squareSeries a q = 1 + a * q * squareSeries (a * q ^ 2) q := by
  have ha := squareTerm_summable a q hq
  have haTail : Summable (fun n : ℕ => squareTerm a q (n + 1)) := by
    simpa [Function.comp_def] using ha.comp_injective Nat.succ_injective
  have haq := squareTerm_summable (a * q ^ 2) q hq
  have htail :
      (∑' n : ℕ, squareTerm a q (n + 1)) =
        a * q * squareSeries (a * q ^ 2) q := by
    rw [squareSeries, ← tsum_mul_left]
    exact tsum_congr (squareTerm_succ a q)
  rw [squareSeries, ha.tsum_eq_zero_add, htail]
  simp [squareTerm]

/-- The global product splits into its first factor and the product at the
shifted parameter. -/
theorem baseProduct_split (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) =
      (1 + a * q ^ 2) *
        qPochhammerInfinity (-(a * q ^ 2) * q ^ 2) (q ^ 2) := by
  simpa [show 2 * 0 + 2 = 2 by omega] using
    shiftedProduct_succ a q 0 hq

/-- After multiplication by the global product, the source-left side obeys
the same inhomogeneous q-difference equation as the continued right side. -/
theorem productSquareSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) * squareSeries a q =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) +
        a * q * (1 + a * q ^ 2) *
          (qPochhammerInfinity (-(a * q ^ 2) * q ^ 2) (q ^ 2) *
            squareSeries (a * q ^ 2) q) := by
  rw [squareSeries_functional a q hq, baseProduct_split a q hq]
  ring

/-- Difference between the two sides of the corrected identity. -/
noncomputable def difference (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2) * squareSeries a q -
    continuedSeries a q

/-- The common inhomogeneous term cancels, leaving a homogeneous
q-difference equation for the error. -/
theorem difference_functional (a q : ℂ) (hq : chapterDomain q) :
    difference a q =
      a * q * (1 + a * q ^ 2) * difference (a * q ^ 2) q := by
  rw [difference, difference, productSquareSeries_functional a q hq,
    continuedSeries_functional a q hq]
  ring

/-! ## Iteration and quadratic decay -/

/-- The exact multiplier obtained after `N` q-difference steps. -/
noncomputable def multiplier (a q : ℂ) (N : ℕ) : ℂ :=
  a ^ N * q ^ (N ^ 2) *
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) N

/-- Iterating the homogeneous q-difference equation exposes a factor with
quadratic q-decay. -/
theorem difference_iterate (a q : ℂ) (hq : chapterDomain q) (N : ℕ) :
    difference a q =
      multiplier a q N * difference (a * (q ^ 2) ^ N) q := by
  induction N with
  | zero => simp [multiplier]
  | succ N ih =>
      calc
        difference a q =
            multiplier a q N * difference (a * (q ^ 2) ^ N) q := ih
        _ = multiplier a q N *
              ((a * (q ^ 2) ^ N) * q *
                (1 + (a * (q ^ 2) ^ N) * q ^ 2) *
                  difference ((a * (q ^ 2) ^ N) * q ^ 2) q) := by
            rw [difference_functional (a * (q ^ 2) ^ N) q hq]
        _ = multiplier a q (N + 1) *
              difference (a * (q ^ 2) ^ (N + 1)) q := by
            have hsquare : (N + 1) ^ 2 = N ^ 2 + (2 * N + 1) := by ring
            rw [multiplier, multiplier,
              RNotes.Upstream.finiteQPoch_succ, hsquare, pow_add, pow_succ]
            ring

/-- The exact iteration multiplier tends to zero. -/
theorem multiplier_tendsto_zero (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (multiplier a q) atTop (𝓝 0) := by
  have hmonomial : Tendsto
      (fun N : ℕ => a ^ N * q ^ (N ^ 2)) atTop (𝓝 0) :=
    (squareTerm_summable a q hq).tendsto_atTop_zero
  have hprefix := tendsto_finiteQPoch_atTop
    (-a * q ^ 2) (q ^ 2) (Entry_1_4_14.norm_q_sq_lt_one q hq)
  change Tendsto
    (fun N : ℕ => a ^ N * q ^ (N ^ 2) *
      RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) N)
      atTop (𝓝 0)
  simpa only [zero_mul] using hmonomial.mul hprefix

/-- The parameter orbit used by the iteration converges to zero. -/
theorem parameter_tendsto_zero (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => a * (q ^ 2) ^ N) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Entry_1_4_14.norm_q_sq_lt_one q hq)
  simpa using ht.const_mul a

/-- The partial-theta series is continuous along the quadratic parameter
orbit and tends to its constant term. -/
theorem squareSeries_parameter_tendsto_one (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => squareSeries (a * (q ^ 2) ^ N) q)
      atTop (𝓝 1) := by
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hbound : Summable (fun n : ℕ => ‖squareTerm a q n‖) :=
    (squareTerm_summable a q hq).norm
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => squareTerm (a * (q ^ 2) ^ N) q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero => simp [squareTerm, limitTerm]
    | succ n =>
        have ht := (parameter_tendsto_zero a q hq).pow (n + 1)
        have ht' := ht.mul_const (q ^ ((n + 1) ^ 2))
        simpa [squareTerm, limitTerm] using ht'
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖squareTerm (a * (q ^ 2) ^ N) q n‖ ≤
          ‖squareTerm a q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hQN : ‖(q ^ 2) ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg (q ^ 2))
          (Entry_1_4_14.norm_q_sq_lt_one q hq).le
      simp only [squareTerm, norm_mul, norm_pow]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg a)
        (by simpa [norm_pow] using hQN)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [squareSeries, limitTerm] using ht

/-- The continued right series also tends to its constant term along the
quadratic parameter orbit.  The proof uses one uniform bound for all finite
`(-q;q)_n` prefixes and one for all shifted infinite-product tails. -/
theorem continuedSeries_parameter_tendsto_one (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => continuedSeries (a * (q ^ 2) ^ N) q)
      atTop (𝓝 1) := by
  let Q : ℂ := q ^ 2
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_negFinite_norm_bound q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_shiftedProduct_norm_bound a q hq
  let majorTerm : ℕ → ℝ
    | 0 => C₂
    | n + 1 =>
        (C₁ * C₂) *
          (‖a‖ ^ (n + 1) *
            ‖q‖ ^ RNotesQseries.triangular (n + 1))
  have hbase := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  have hshift : Summable (fun n : ℕ =>
      ‖a‖ ^ (n + 1) *
        ‖q‖ ^ RNotesQseries.triangular (n + 1)) := by
    simpa [Function.comp_def, norm_pow] using
      hbase.comp_injective Nat.succ_injective
  have hmajorTail : Summable (fun n : ℕ => majorTerm (n + 1)) := by
    simpa [majorTerm] using hshift.mul_left (C₁ * C₂)
  have hbound : Summable majorTerm :=
    (summable_nat_add_iff (f := majorTerm) 1).1
      (by simpa [Nat.add_comm] using hmajorTail)
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => continuedTerm (a * (q ^ 2) ^ N) q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        have ht := tendsto_qPochhammerInfinity_parameter_qpow
          (-a * q ^ 2) (q ^ 2)
            (Entry_1_4_14.norm_q_sq_lt_one q hq)
        have heq :
            (fun N : ℕ => continuedTerm (a * (q ^ 2) ^ N) q 0) =
              (fun N : ℕ => qPochhammerInfinity
                ((-a * q ^ 2) * (q ^ 2) ^ N) (q ^ 2)) := by
          funext N
          simp only [continuedTerm]
          have harg :
              -(a * (q ^ 2) ^ N) * q ^ 2 =
                (-a * q ^ 2) * (q ^ 2) ^ N := by ring
          rw [harg]
        rw [heq]
        exact ht
    | succ n =>
        have hpow := (parameter_tendsto_zero a q hq).pow (n + 1)
        have hproductBase := tendsto_qPochhammerInfinity_parameter_qpow
          ((-a * q ^ 2) * (q ^ 2) ^ (n + 1)) (q ^ 2)
            (Entry_1_4_14.norm_q_sq_lt_one q hq)
        have hproduct : Tendsto
            (fun N : ℕ => qPochhammerInfinity
              ((-(a * (q ^ 2) ^ N) * q ^ 2) *
                (q ^ 2) ^ (n + 1)) (q ^ 2))
            atTop (𝓝 1) := by
          apply hproductBase.congr'
          exact Eventually.of_forall fun N => by
            ring
        have hconstant : Tendsto
            (fun _ : ℕ => RNotes.Upstream.finiteQPoch (-q) q n)
            atTop (𝓝 (RNotes.Upstream.finiteQPoch (-q) q n)) :=
          tendsto_const_nhds
        have ht :=
          (((hconstant.mul hpow).mul_const
            (q ^ RNotesQseries.triangular (n + 1))).mul hproduct)
        simpa [continuedTerm, limitTerm] using ht
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖continuedTerm (a * (q ^ 2) ^ N) q n‖ ≤ majorTerm n := by
    exact Eventually.of_forall fun N n => by
      have hQN : ‖(q ^ 2) ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg (q ^ 2))
          (Entry_1_4_14.norm_q_sq_lt_one q hq).le
      have hparam : ‖a * (q ^ 2) ^ N‖ ≤ ‖a‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg a) hQN
      have hparamNorm : ‖a‖ * (‖q‖ ^ 2) ^ N ≤ ‖a‖ := by
        simpa [norm_pow] using hparam
      cases n with
      | zero =>
          have hparamEq :
              -(a * (q ^ 2) ^ N) * q ^ 2 =
                (-a * q ^ 2) * (q ^ 2) ^ N := by ring
          simpa only [continuedTerm, majorTerm, hparamEq] using hC₂ N
      | succ n =>
          simp only [continuedTerm, majorTerm, norm_mul, norm_pow]
          have htailEq :
              (-(a * (q ^ 2) ^ N) * q ^ 2) *
                  (q ^ 2) ^ (n + 1) =
                (-a * q ^ 2) * (q ^ 2) ^ (N + n + 1) := by
            rw [show N + n + 1 = N + (n + 1) by omega, pow_add]
            ring
          have htailBound :
              ‖qPochhammerInfinity
                ((-(a * (q ^ 2) ^ N) * q ^ 2) *
                  (q ^ 2) ^ (n + 1)) (q ^ 2)‖ ≤ C₂ := by
            rw [htailEq]
            exact hC₂ (N + n + 1)
          have hfiniteBound := hC₁ n
          calc
            ‖RNotes.Upstream.finiteQPoch (-q) q n‖ *
                    (‖a‖ * (‖q‖ ^ 2) ^ N) ^ (n + 1) *
                  ‖q‖ ^ RNotesQseries.triangular (n + 1) *
                ‖qPochhammerInfinity
                  ((-(a * (q ^ 2) ^ N) * q ^ 2) *
                    (q ^ 2) ^ (n + 1)) (q ^ 2)‖ ≤
                C₁ * ‖a‖ ^ (n + 1) *
                  ‖q‖ ^ RNotesQseries.triangular (n + 1) * C₂ := by
              gcongr
            _ = majorTerm (n + 1) := by
              simp only [majorTerm]
              ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [continuedSeries, limitTerm] using ht

/-- Consequently the iterated error tends to zero at the end of the
parameter orbit. -/
theorem difference_parameter_tendsto_zero (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => difference (a * (q ^ 2) ^ N) q)
      atTop (𝓝 0) := by
  have hproductBase := tendsto_qPochhammerInfinity_parameter_qpow
    (-a * q ^ 2) (q ^ 2) (Entry_1_4_14.norm_q_sq_lt_one q hq)
  have hproduct : Tendsto
      (fun N : ℕ => qPochhammerInfinity
        (-(a * (q ^ 2) ^ N) * q ^ 2) (q ^ 2))
      atTop (𝓝 1) := by
    apply hproductBase.congr'
    exact Eventually.of_forall fun N => by ring
  have hsquare := squareSeries_parameter_tendsto_one a q hq
  have hcontinued := continuedSeries_parameter_tendsto_one a q hq
  simpa [difference] using (hproduct.mul hsquare).sub hcontinued

/-- The denominator-free continuation of Entry 1.6.2 holds for every
complex `a` in the chapter domain.  This is the source-facing corrected
identity. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  have hright := (multiplier_tendsto_zero a q hq).mul
    (difference_parameter_tendsto_zero a q hq)
  have hrightZero : Tendsto
      (fun N : ℕ => multiplier a q N *
        difference (a * (q ^ 2) ^ N) q) atTop (𝓝 0) := by
    simpa using hright
  have hconstant : Tendsto (fun _ : ℕ => difference a q)
      atTop (𝓝 (difference a q)) := tendsto_const_nhds
  have hconstantZero : Tendsto (fun _ : ℕ => difference a q)
      atTop (𝓝 0) := by
    apply hrightZero.congr'
    exact Eventually.of_forall fun N => (difference_iterate a q hq N).symm
  have hzero : difference a q = 0 :=
    tendsto_nhds_unique hconstant hconstantZero
  simpa [correctedStatement, difference, sub_eq_zero] using hzero

/-! ## Exact relation to the printed quotient series -/

/-- On the denominator-regular locus, the outside infinite product cancels
each finite denominator and leaves exactly the shifted tail used in the
continued series. -/
theorem product_mul_literalRightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        literalRightSeries a q = continuedSeries a q := by
  rw [literalRightSeries, continuedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [literalRightTerm, continuedTerm]
  | succ n =>
      have hsplit := qPochhammerInfinity_eq_finite_mul_shift
        (-a * q ^ 2) (q ^ 2)
          (Entry_1_4_14.norm_q_sq_lt_one q hq) (n + 1)
      have hdenn : RNotes.Upstream.finiteQPoch
          (-(a * q ^ 2)) (q ^ 2) (n + 1) ≠ 0 := by
        simpa only [neg_mul] using hden (n + 1)
      rw [hsplit]
      unfold literalRightTerm continuedTerm
      field_simp [hdenn]

/-- Wherever every printed denominator is nonzero, cancellation recovers
the literal identity in Entry 1.6.2. -/
theorem regularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  have hbridge := product_mul_literalRightSeries a q hq hden
  have hproduct := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 2)
      (Entry_1_4_14.norm_q_sq_lt_one q hq) hden
  rw [correctedStatement, ← hbridge] at hcorrected
  rw [literalStatement]
  exact mul_left_cancel₀ hproduct hcorrected

/-- This finite-prefix cancellation is the precise relation between the
printed quotient notation and its denominator-free continuation. -/
theorem relationToSource (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
      literalRightSeries a q = continuedSeries a q :=
  product_mul_literalRightSeries a q hq hden

end RNotes.PartII.Chapter01.Entry_1_6_2


