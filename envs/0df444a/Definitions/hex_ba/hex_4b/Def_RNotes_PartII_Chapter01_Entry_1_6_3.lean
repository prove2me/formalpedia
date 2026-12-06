-- Prove2me | Definitions.hex_ba.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_6_3
-- name    : RNotes_PartII_Chapter01_Entry_1_6_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:08:57.537533+00:00
-- url     : https://prove2.me/theorems/ba4ba0bc-ba05-5997-aea3-b68e0db6db4f
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_3
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_3 of the rnote repository at 163a232e.

import Definitions.hex_13.hex_dc.Def_RNotes_PartII_Chapter01_Entry_1_6_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.3

Andrews--Berndt, Part II, Entry 1.6.3, printed page 25 (one-based chapter
PDF page 21), states, for arbitrary complex `a`,

    ∑ n≥0 (-1)^n a^n q^(n(n+1)/2)
      = ∑ n≥0 (-1)^n (q;q²)_n a^(2n) q^(n(n+1))
          / (-a*q;q)_(2n+1).

The printed finite denominator can vanish.  We clear it with
`(-a*q;q)∞`.  The corrected identity is proved by a new elementary
q-difference certificate, rather than the source's two limiting
specializations of (1.2.1).
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_3

open RNotes
open Filter
open scoped Topology BigOperators

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Nonvanishing of every finite denominator printed on the right. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (-a * q) q (2 * n + 1) ≠ 0

/-- The partial-theta summand on the left. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n *
    q ^ RNotesQseries.triangular n

/-- The source-left partial-theta series. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The quotient summand printed on the right.  The source exponent
`n(n+1)` is written as twice the forward triangular number. -/
noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) n * a ^ (2 * n) *
      q ^ (2 * RNotesQseries.triangular n) /
    RNotes.Upstream.finiteQPoch (-a * q) q (2 * n + 1)

/-- The complete printed right series. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- Entry 1.6.3 in literal quotient notation. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q = literalRightSeries a q

/-- After multiplication by the global product, the finite denominator
cancels and leaves this shifted infinite-product tail. -/
noncomputable def continuedTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
    RNotes.Upstream.finiteQPoch q (q ^ 2) n * a ^ (2 * n) *
    q ^ (2 * RNotesQseries.triangular n) *
      qPochhammerInfinity
        ((-a * q) * q ^ (2 * n + 1)) q

/-- The denominator-free continuation of the product-multiplied right side. -/
noncomputable def continuedSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedTerm a q n

/-- The corrected, everywhere-defined identity. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q) q * leftSeries a q =
    continuedSeries a q

/-- The printed arbitrary-`a` domain permits a zero denominator: at
`q=1/2, a=-2`, the first denominator is zero. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h 0
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## Absolute convergence -/

/-- Triangular q-decay makes the partial-theta series summable for every
complex parameter. -/
theorem leftTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm a q) := by
  have hmajor := EntirePochSeries.summable_pow_mul_triangular
    ‖a‖ q (norm_nonneg a) hq
  apply hmajor.of_norm_bounded
  intro n
  simp [leftTerm, norm_pow]

/-- The finite `(q;q²)_n` prefixes are uniformly bounded. -/
theorem exists_oddFinite_norm_bound (q : ℂ) (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ ≤ C := by
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_norm_bound
    q (q ^ 2) (Entry_1_4_14.norm_q_sq_lt_one q hq)
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg
    (RNotes.Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC 0)

/-- The shifted tails in the continued terms are uniformly bounded. -/
theorem exists_shiftedProduct_norm_bound (a q : ℂ)
    (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖qPochhammerInfinity
        ((-a * q) * q ^ (2 * n + 1)) q‖ ≤ C := by
  have ht := tendsto_qPochhammerInfinity_parameter_qpow
    (-a * q ^ 2) q hq
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨C, ?_, ?_⟩
  · have hzero :
        ‖qPochhammerInfinity (-a * q ^ 2) q‖ ≤ C :=
      hC _ ⟨0, by simp⟩
    exact (norm_nonneg
      (qPochhammerInfinity (-a * q ^ 2) q)).trans hzero
  · intro n
    have hn := hC _ ⟨2 * n, rfl⟩
    have harg :
        (-a * q) * q ^ (2 * n + 1) =
          (-a * q ^ 2) * q ^ (2 * n) := by
      rw [show 2 * n + 1 = 2 * n + 1 by rfl, pow_succ]
      ring
    simpa only [harg] using hn

/-- The denominator-free right series is absolutely summable. -/
theorem continuedTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (continuedTerm a q) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_oddFinite_norm_bound q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_shiftedProduct_norm_bound a q hq
  have hbase := EntirePochSeries.summable_pow_mul_triangular
    (‖a‖ ^ 2) (q ^ 2) (pow_nonneg (norm_nonneg a) 2)
      (Entry_1_4_14.norm_q_sq_lt_one q hq)
  have hmajor : Summable (fun n : ℕ =>
      (C₁ * C₂) *
        ((‖a‖ ^ 2) ^ n *
          (‖q‖ ^ 2) ^ RNotesQseries.triangular n)) := by
    simpa [norm_pow] using hbase.mul_left (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro n
  simp only [continuedTerm, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow]
  have hqpow : ‖q‖ ^ (2 * RNotesQseries.triangular n) =
      (‖q‖ ^ 2) ^ RNotesQseries.triangular n := by
    rw [← pow_mul]
  have hapow : ‖a‖ ^ (2 * n) = (‖a‖ ^ 2) ^ n := by
    rw [pow_mul]
  rw [hqpow, hapow, one_mul]
  calc
    ‖RNotes.Upstream.finiteQPoch q (q ^ 2) n‖ *
          (‖a‖ ^ 2) ^ n *
          (‖q‖ ^ 2) ^ RNotesQseries.triangular n *
          ‖qPochhammerInfinity
            ((-a * q) * q ^ (2 * n + 1)) q‖ ≤
        C₁ * (‖a‖ ^ 2) ^ n *
          (‖q‖ ^ 2) ^ RNotesQseries.triangular n * C₂ := by
      gcongr
      · exact hC₁ n
      · exact hC₂ n
    _ = (C₁ * C₂) *
          ((‖a‖ ^ 2) ^ n *
            (‖q‖ ^ 2) ^ RNotesQseries.triangular n) := by ring

/-! ## The elementary q-difference certificate -/

/-- Splitting one factor from any tail occurring in the continued series. -/
theorem shiftedProduct_one (a q : ℂ) (k : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity ((-a * q) * q ^ k) q =
      (1 + a * q ^ (k + 1)) *
        qPochhammerInfinity ((-a * q) * q ^ (k + 1)) q := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    ((-a * q) * q ^ k) q hq 1
  calc
    qPochhammerInfinity ((-a * q) * q ^ k) q =
        RNotes.Upstream.finiteQPoch ((-a * q) * q ^ k) q 1 *
          qPochhammerInfinity (((-a * q) * q ^ k) * q) q := by
      simpa using hsplit
    _ = (1 + a * q ^ (k + 1)) *
          qPochhammerInfinity ((-a * q) * q ^ (k + 1)) q := by
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_zero, pow_zero]
      have hpow : q ^ (k + 1) = q ^ k * q := by rw [pow_succ]
      rw [hpow]
      ring

/-- The certificate is the continued summand multiplied by the preceding
linear factor. -/
noncomputable def certificate (a q : ℂ) (n : ℕ) : ℂ :=
  continuedTerm a q n * (1 + a * q ^ (2 * n + 1))

/-- The sum of a continued term and the shifted-parameter correction is the
forward difference of the explicit certificate. -/
theorem continuedDifference_eq_certificate (a q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    continuedTerm a q n +
        a * q * (1 + a * q) * continuedTerm (a * q) q n =
      certificate a q n - certificate a q (n + 1) := by
  have hfirst := shiftedProduct_one a q (2 * n + 1) hq
  have hsecond := shiftedProduct_one a q (2 * n + 2) hq
  have hshiftArg :
      (-(a * q) * q) * q ^ (2 * n + 1) =
        (-a * q) * q ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
    ring
  have htri := RNotesQseries.triangular_succ n
  have htwoSucc : 2 * (n + 1) = 2 * n + 2 := by omega
  have htwoTri :
      2 * (RNotesQseries.triangular n + n.succ) =
        2 * RNotesQseries.triangular n + (2 * n + 2) := by omega
  unfold certificate continuedTerm
  rw [hshiftArg, hfirst, hsecond,
    RNotes.Upstream.finiteQPoch_succ, htri, htwoSucc, htwoTri]
  simp only [pow_add, mul_pow]
  ring

/-- The certificate series is absolutely summable. -/
theorem certificate_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (certificate a q) := by
  have hterm := continuedTerm_summable a q hq
  have hmajor : Summable (fun n : ℕ =>
      (1 + ‖a‖) * ‖continuedTerm a q n‖) :=
    hterm.norm.mul_left (1 + ‖a‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [certificate, norm_mul]
  have hqpow : ‖q ^ (2 * n + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖continuedTerm a q n‖ * ‖1 + a * q ^ (2 * n + 1)‖ ≤
        ‖continuedTerm a q n‖ *
          (1 + ‖a‖ * ‖q ^ (2 * n + 1)‖) := by
      gcongr
      simpa [norm_mul] using norm_add_le 1 (a * q ^ (2 * n + 1))
    _ ≤ ‖continuedTerm a q n‖ * (1 + ‖a‖) := by
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg a) hqpow
    _ = (1 + ‖a‖) * ‖continuedTerm a q n‖ := by ring

/-- The telescoping certificate differences sum to the initial certificate. -/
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

/-- The initial certificate is exactly the global product. -/
theorem certificate_zero (a q : ℂ) (hq : chapterDomain q) :
    certificate a q 0 = qPochhammerInfinity (-a * q) q := by
  have hsplit := shiftedProduct_one a q 0 hq
  rw [certificate, continuedTerm]
  simp only [pow_zero, one_mul, RNotes.Upstream.finiteQPoch_zero,
    RNotesQseries.triangular_zero]
  simpa [mul_comm] using hsplit.symm

/-- The continued right side satisfies the elementary q-difference equation

`H(a) = (-a*q;q)∞ - a*q*(1+a*q)*H(a*q)`.
-/
theorem continuedSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    continuedSeries a q = qPochhammerInfinity (-a * q) q -
      a * q * (1 + a * q) * continuedSeries (a * q) q := by
  have ha := continuedTerm_summable a q hq
  have haq := continuedTerm_summable (a * q) q hq
  have hscaled := haq.mul_left (a * q * (1 + a * q))
  have hsum :
      continuedSeries a q +
          a * q * (1 + a * q) * continuedSeries (a * q) q =
        qPochhammerInfinity (-a * q) q := by
    calc
      continuedSeries a q +
            a * q * (1 + a * q) * continuedSeries (a * q) q =
          (∑' n : ℕ, continuedTerm a q n) +
            ∑' n : ℕ,
              a * q * (1 + a * q) * continuedTerm (a * q) q n := by
        rw [continuedSeries, continuedSeries, tsum_mul_left]
      _ = ∑' n : ℕ, (continuedTerm a q n +
            a * q * (1 + a * q) * continuedTerm (a * q) q n) :=
        (ha.tsum_add hscaled).symm
      _ = ∑' n : ℕ, (certificate a q n - certificate a q (n + 1)) :=
        tsum_congr (continuedDifference_eq_certificate a q hq)
      _ = certificate a q 0 := tsum_certificate_difference a q hq
      _ = qPochhammerInfinity (-a * q) q := certificate_zero a q hq
  linear_combination hsum

/-! ## The matching q-difference equation on the left -/

/-- Shifting the partial-theta summand isolates `-a*q`. -/
theorem leftTerm_succ (a q : ℂ) (n : ℕ) :
    leftTerm a q (n + 1) = -a * q * leftTerm (a * q) q n := by
  rw [leftTerm, leftTerm, RNotesQseries.triangular_succ]
  simp only [pow_add, mul_pow]
  rw [pow_succ q n]
  ring

/-- The partial-theta series satisfies `F(a)=1-a*q*F(a*q)`. -/
theorem leftSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    leftSeries a q = 1 - a * q * leftSeries (a * q) q := by
  have ha := leftTerm_summable a q hq
  have htail :
      (∑' n : ℕ, leftTerm a q (n + 1)) =
        -a * q * leftSeries (a * q) q := by
    rw [leftSeries, ← tsum_mul_left]
    exact tsum_congr (leftTerm_succ a q)
  rw [leftSeries, ha.tsum_eq_zero_add, htail]
  simp [leftTerm]
  ring

/-- The product-multiplied left side satisfies the same inhomogeneous
q-difference equation as the continued right side. -/
theorem productLeftSeries_functional (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-a * q) q * leftSeries a q =
      qPochhammerInfinity (-a * q) q -
        a * q * (1 + a * q) *
          (qPochhammerInfinity (-(a * q) * q) q *
            leftSeries (a * q) q) := by
  rw [leftSeries_functional a q hq]
  have hsplit := shiftedProduct_one a q 0 hq
  simp only [pow_zero, mul_one, zero_add, pow_one] at hsplit
  rw [hsplit]
  ring

/-- Difference between the two sides of the corrected identity. -/
noncomputable def difference (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) q * leftSeries a q -
    continuedSeries a q

/-- The common inhomogeneous term cancels from the two recurrences. -/
theorem difference_functional (a q : ℂ) (hq : chapterDomain q) :
    difference a q =
      -a * q * (1 + a * q) * difference (a * q) q := by
  rw [difference, difference, productLeftSeries_functional a q hq,
    continuedSeries_functional a q hq]
  ring

/-! ## Iteration and decay -/

/-- The exact multiplier after `N` parameter shifts. -/
noncomputable def multiplier (a q : ℂ) (N : ℕ) : ℂ :=
  (-1 : ℂ) ^ N * a ^ N *
    q ^ RNotesQseries.triangular N *
      RNotes.Upstream.finiteQPoch (-a * q) q N

/-- Iterating the homogeneous error recurrence exposes triangular q-decay. -/
theorem difference_iterate (a q : ℂ) (hq : chapterDomain q) (N : ℕ) :
    difference a q =
      multiplier a q N * difference (a * q ^ N) q := by
  induction N with
  | zero => simp [multiplier]
  | succ N ih =>
      calc
        difference a q =
            multiplier a q N * difference (a * q ^ N) q := ih
        _ = multiplier a q N *
              (-(a * q ^ N) * q * (1 + (a * q ^ N) * q) *
                difference ((a * q ^ N) * q) q) := by
            rw [difference_functional (a * q ^ N) q hq]
        _ = multiplier a q (N + 1) *
              difference (a * q ^ (N + 1)) q := by
            rw [multiplier, multiplier,
              RNotes.Upstream.finiteQPoch_succ,
              RNotesQseries.triangular_succ, pow_succ]
            simp only [pow_add]
            rw [pow_succ q N]
            ring

/-- The iteration multiplier tends to zero. -/
theorem multiplier_tendsto_zero (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (multiplier a q) atTop (𝓝 0) := by
  have hmonomial : Tendsto
      (fun N : ℕ => (-1 : ℂ) ^ N * a ^ N *
        q ^ RNotesQseries.triangular N) atTop (𝓝 0) :=
    (leftTerm_summable a q hq).tendsto_atTop_zero
  have hprefix := tendsto_finiteQPoch_atTop (-a * q) q hq
  change Tendsto (fun N : ℕ =>
    ((-1 : ℂ) ^ N * a ^ N * q ^ RNotesQseries.triangular N) *
      RNotes.Upstream.finiteQPoch (-a * q) q N) atTop (𝓝 0)
  simpa only [zero_mul] using hmonomial.mul hprefix

/-- The parameter orbit converges to zero. -/
theorem parameter_tendsto_zero (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa using ht.const_mul a

/-- The partial-theta series tends to its constant term along the parameter
orbit. -/
theorem leftSeries_parameter_tendsto_one (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => leftSeries (a * q ^ N) q)
      atTop (𝓝 1) := by
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hbound : Summable (fun n : ℕ => ‖leftTerm a q n‖) :=
    (leftTerm_summable a q hq).norm
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => leftTerm (a * q ^ N) q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero => simp [leftTerm, limitTerm]
    | succ n =>
        have ht := (parameter_tendsto_zero a q hq).pow (n + 1)
        have ht' := ht.mul_const
          ((-1 : ℂ) ^ (n + 1) *
            q ^ RNotesQseries.triangular (n + 1))
        simpa [leftTerm, limitTerm, mul_assoc, mul_comm, mul_left_comm] using ht'
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖leftTerm (a * q ^ N) q n‖ ≤ ‖leftTerm a q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hparam : ‖a * q ^ N‖ ≤ ‖a‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg a) hqN
      have hparamNorm : ‖a‖ * ‖q‖ ^ N ≤ ‖a‖ := by
        simpa [norm_pow] using hparam
      simp only [leftTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
      gcongr
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [leftSeries, limitTerm] using ht

/-- All infinite products on the full parameter orbit are uniformly bounded. -/
theorem exists_orbitProduct_norm_bound (a q : ℂ)
    (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      ‖qPochhammerInfinity ((-a * q ^ 2) * q ^ m) q‖ ≤ C := by
  have ht := tendsto_qPochhammerInfinity_parameter_qpow
    (-a * q ^ 2) q hq
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  refine ⟨C, ?_, ?_⟩
  · have hzero : ‖qPochhammerInfinity (-a * q ^ 2) q‖ ≤ C :=
      hC _ ⟨0, by simp⟩
    exact (norm_nonneg (qPochhammerInfinity (-a * q ^ 2) q)).trans hzero
  · intro m
    exact hC _ ⟨m, rfl⟩

/-- The continued series tends to its constant term along `a*q^N`. -/
theorem continuedSeries_parameter_tendsto_one (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => continuedSeries (a * q ^ N) q)
      atTop (𝓝 1) := by
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_oddFinite_norm_bound q hq
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_orbitProduct_norm_bound a q hq
  let majorTerm : ℕ → ℝ
    | 0 => C₂
    | n + 1 =>
        (C₁ * C₂) *
          ((‖a‖ ^ 2) ^ (n + 1) *
            (‖q‖ ^ 2) ^ RNotesQseries.triangular (n + 1))
  have hbase := EntirePochSeries.summable_pow_mul_triangular
    (‖a‖ ^ 2) (q ^ 2) (pow_nonneg (norm_nonneg a) 2)
      (Entry_1_4_14.norm_q_sq_lt_one q hq)
  have hshift : Summable (fun n : ℕ =>
      (‖a‖ ^ 2) ^ (n + 1) *
        (‖q‖ ^ 2) ^ RNotesQseries.triangular (n + 1)) := by
    simpa [Function.comp_def, norm_pow] using
      hbase.comp_injective Nat.succ_injective
  have hmajorTail : Summable (fun n : ℕ => majorTerm (n + 1)) := by
    simpa [majorTerm] using hshift.mul_left (C₁ * C₂)
  have hbound : Summable majorTerm :=
    (summable_nat_add_iff (f := majorTerm) 1).1
      (by simpa [Nat.add_comm] using hmajorTail)
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => continuedTerm (a * q ^ N) q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        have ht := tendsto_qPochhammerInfinity_parameter_qpow
          (-a * q ^ 2) q hq
        have heq :
            (fun N : ℕ => continuedTerm (a * q ^ N) q 0) =
              (fun N : ℕ => qPochhammerInfinity
                ((-a * q ^ 2) * q ^ N) q) := by
          funext N
          simp only [continuedTerm, pow_zero, one_mul,
            RNotes.Upstream.finiteQPoch_zero,
            RNotesQseries.triangular_zero]
          ring_nf
        rw [heq]
        exact ht
    | succ n =>
        let m := n + 1
        have hpow := (parameter_tendsto_zero a q hq).pow (2 * m)
        have hproductBase := tendsto_qPochhammerInfinity_parameter_qpow
          ((-a * q) * q ^ (2 * m + 1)) q hq
        have hproduct : Tendsto
            (fun N : ℕ => qPochhammerInfinity
              ((-(a * q ^ N) * q) * q ^ (2 * m + 1)) q)
            atTop (𝓝 1) := by
          apply hproductBase.congr'
          exact Eventually.of_forall fun N => by
            rw [pow_add]
            ring_nf
        have hconstant : Tendsto
            (fun _ : ℕ => (-1 : ℂ) ^ m *
              RNotes.Upstream.finiteQPoch q (q ^ 2) m *
              q ^ (2 * RNotesQseries.triangular m))
            atTop (𝓝 ((-1 : ℂ) ^ m *
              RNotes.Upstream.finiteQPoch q (q ^ 2) m *
              q ^ (2 * RNotesQseries.triangular m))) :=
          tendsto_const_nhds
        have ht := (hconstant.mul hpow).mul hproduct
        simpa [continuedTerm, limitTerm, m, mul_assoc, mul_comm,
          mul_left_comm] using ht
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖continuedTerm (a * q ^ N) q n‖ ≤ majorTerm n := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hparam : ‖a * q ^ N‖ ≤ ‖a‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg a) hqN
      cases n with
      | zero =>
          have harg :
              (-(a * q ^ N) * q) * q ^ 1 =
                (-a * q ^ 2) * q ^ N := by ring
          have htail :
              ‖qPochhammerInfinity
                ((-(a * q ^ N) * q) * q ^ 1) q‖ ≤ C₂ := by
            rw [harg]
            exact hC₂ N
          simpa [continuedTerm, majorTerm] using htail
      | succ n =>
          let m := n + 1
          have htailEq :
              (-(a * q ^ N) * q) * q ^ (2 * m + 1) =
                (-a * q ^ 2) * q ^ (N + 2 * m) := by
            rw [pow_add]
            ring
          have htailBound :
              ‖qPochhammerInfinity
                ((-(a * q ^ N) * q) * q ^ (2 * m + 1)) q‖ ≤ C₂ := by
            rw [htailEq]
            exact hC₂ (N + 2 * m)
          have hfiniteBound := hC₁ m
          have hfiniteBoundOne :
              1 * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) m‖ ≤ C₁ := by
            simpa using hfiniteBound
          have hparamPow : ‖a * q ^ N‖ ^ (2 * m) ≤ ‖a‖ ^ (2 * m) :=
            pow_le_pow_left₀ (norm_nonneg _) hparam (2 * m)
          have hparamPowNorm :
              (‖a‖ * ‖q‖ ^ N) ^ (2 * m) ≤ ‖a‖ ^ (2 * m) := by
            simpa [norm_pow] using hparamPow
          simp only [continuedTerm, majorTerm, norm_mul, norm_pow, norm_neg,
            norm_one, one_pow]
          have hapow : ‖a‖ ^ (2 * m) = (‖a‖ ^ 2) ^ m := by
            rw [pow_mul]
          have hqpow : ‖q‖ ^ (2 * RNotesQseries.triangular m) =
              (‖q‖ ^ 2) ^ RNotesQseries.triangular m := by
            rw [← pow_mul]
          change
            1 * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) m‖ *
                  (‖a‖ * ‖q‖ ^ N) ^ (2 * m) *
                ‖q‖ ^ (2 * RNotesQseries.triangular m) *
              ‖qPochhammerInfinity
                ((-(a * q ^ N) * q) * q ^ (2 * m + 1)) q‖ ≤
              C₁ * C₂ * ((‖a‖ ^ 2) ^ m *
                (‖q‖ ^ 2) ^ RNotesQseries.triangular m)
          calc
            1 * ‖RNotes.Upstream.finiteQPoch q (q ^ 2) m‖ *
                  (‖a‖ * ‖q‖ ^ N) ^ (2 * m) *
                ‖q‖ ^ (2 * RNotesQseries.triangular m) *
              ‖qPochhammerInfinity
                ((-(a * q ^ N) * q) * q ^ (2 * m + 1)) q‖ ≤
              C₁ * ‖a‖ ^ (2 * m) *
                ‖q‖ ^ (2 * RNotesQseries.triangular m) * C₂ := by
              gcongr
            _ = C₁ * C₂ * ((‖a‖ ^ 2) ^ m *
                  (‖q‖ ^ 2) ^ RNotesQseries.triangular m) := by
              rw [hapow, hqpow]
              ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [continuedSeries, limitTerm] using ht

/-- The iterated error tends to zero at the end of the parameter orbit. -/
theorem difference_parameter_tendsto_zero (a q : ℂ)
    (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => difference (a * q ^ N) q)
      atTop (𝓝 0) := by
  have hproductBase := tendsto_qPochhammerInfinity_parameter_qpow
    (-a * q) q hq
  have hproduct : Tendsto
      (fun N : ℕ => qPochhammerInfinity (-(a * q ^ N) * q) q)
      atTop (𝓝 1) := by
    apply hproductBase.congr'
    exact Eventually.of_forall fun N => by ring
  have hleft := leftSeries_parameter_tendsto_one a q hq
  have hcontinued := continuedSeries_parameter_tendsto_one a q hq
  simpa [difference] using (hproduct.mul hleft).sub hcontinued

/-- The denominator-free continuation of Entry 1.6.3 holds for every
complex `a` in the chapter domain. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  have hright := (multiplier_tendsto_zero a q hq).mul
    (difference_parameter_tendsto_zero a q hq)
  have hrightZero : Tendsto
      (fun N : ℕ => multiplier a q N * difference (a * q ^ N) q)
      atTop (𝓝 0) := by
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

/-- On the regular locus, the global product cancels each finite
`2n+1`-factor denominator. -/
theorem product_mul_literalRightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q) q * literalRightSeries a q =
      continuedSeries a q := by
  rw [literalRightSeries, continuedSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq (2 * n + 1)
  have hdenn : RNotes.Upstream.finiteQPoch
      (-(a * q)) q (2 * n + 1) ≠ 0 := by
    simpa only [neg_mul] using hden n
  rw [hsplit]
  unfold literalRightTerm continuedTerm
  field_simp [hdenn]

/-- Odd-length denominator admissibility implies nonvanishing of every
finite prefix, which is the regularity criterion for the infinite product. -/
theorem denominatorAdmissible_full (a q : ℂ)
    (hden : DenominatorAdmissible a q) :
    ∀ N : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q N ≠ 0 := by
  intro N
  have hlarge := hden N
  have hsplit := finiteQPoch_add (-a * q) q N (N + 1)
  rw [show 2 * N + 1 = N + (N + 1) by omega, hsplit] at hlarge
  intro hzero
  rw [hzero, zero_mul] at hlarge
  exact hlarge rfl

/-- On the finite-denominator regular locus, the corrected theorem is
exactly the identity printed in Entry 1.6.3. -/
theorem regularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  have hbridge := product_mul_literalRightSeries a q hq hden
  have hproduct := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q) q hq (denominatorAdmissible_full a q hden)
  rw [correctedStatement, ← hbridge] at hcorrected
  rw [literalStatement]
  exact mul_left_cancel₀ hproduct hcorrected

/-- Finite-prefix cancellation is the exact relation between the printed
quotients and the denominator-free continuation. -/
theorem relationToSource (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (-a * q) q * literalRightSeries a q =
      continuedSeries a q :=
  product_mul_literalRightSeries a q hq hden

end RNotes.PartII.Chapter01.Entry_1_6_3


