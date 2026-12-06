-- Prove2me | Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
-- name    : RNotes_PartII_Chapter01_Entry_1_6_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:10:19.661458+00:00
-- url     : https://prove2.me/theorems/370f64c1-cbd0-5777-acd0-6ad9a87f77d3
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_4
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_4 of the rnote repository at 163a232e.

import Definitions.hex_ba.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_6_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.4

Andrews--Berndt, Part II, Entry 1.6.4, printed page 25 (with its proof
continuing on page 26), states that for `|a*q| < 1`,

    ∑ n≥0 (-a*q)^n / (-a*q²;q²)_n
      = ∑ n≥0 (-1)^n*a^n*q^(n(n+1)/2) / (-a*q;q)_n.

The source obtains the identity by specializing (1.2.8).  Here we give an
elementary coefficient proof.  After setting `x=a*q`, expand each reciprocal
finite product by the analytic q-binomial theorem and regroup the resulting
absolutely summable double series by total degree.  Both finite coefficients
reduce to

    ∑_{j=0}^{k-1} q^j [k-1 choose j]_(q²) = (-q;q)_(k-1),

the Gauss finite identity already proved for Entry 1.5.1.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_4

open RNotes
open scoped BigOperators Topology

/-! ## Source formulation and normalization -/

/-- The chapter convention together with the printed local condition. -/
def sourceDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * q‖ < 1

/-- The summand on the left of Entry 1.6.4. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a * q) ^ n /
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n

/-- The left series. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The summand on the right of Entry 1.6.4. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-a * q) q n

/-- The right series. -/
noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- The identity exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  leftSeries a q = rightSeries a q

/-- The normalized left summand after writing `x=a*q`. -/
noncomputable def normalizedLeftTerm (x q : ℂ) (n : ℕ) : ℂ :=
  (-x) ^ n /
    RNotes.Upstream.finiteQPoch (-x * q) (q ^ 2) n

/-- The normalized left series. -/
noncomputable def normalizedLeftSeries (x q : ℂ) : ℂ :=
  ∑' n : ℕ, normalizedLeftTerm x q n

/-- The normalized right summand.  Its q-power is the backward triangular
number because the factor `q^n` has been absorbed into `x^n`. -/
noncomputable def normalizedRightTerm (x q : ℂ) (n : ℕ) : ℂ :=
  (-x) ^ n * q ^ Entry_1_6_1.backwardTriangular n /
    RNotes.Upstream.finiteQPoch (-x) q n

/-- The normalized right series. -/
noncomputable def normalizedRightSeries (x q : ℂ) : ℂ :=
  ∑' n : ℕ, normalizedRightTerm x q n

/-- A product parameter of norm less than one has no zero finite prefix. -/
theorem finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (z Q : ℂ) (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch z Q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖z‖ * ‖Q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖Q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  have hlt : ‖z‖ * ‖Q‖ ^ k < 1 := by
    calc
      ‖z‖ * ‖Q‖ ^ k ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg z)
      _ = ‖z‖ := by ring
      _ < 1 := hz
  exact (ne_of_lt hlt) hnorm

/-- Squaring the base preserves the chapter condition. -/
theorem norm_q_sq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_q_sq_lt_one q hsource.1

/-- The shifted left product parameter remains in the open unit disk. -/
theorem norm_aq_sq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖-a * q ^ 2‖ < 1 := by
  rw [norm_mul, norm_neg, norm_pow]
  have hqle : ‖q‖ ≤ 1 := hsource.1.le
  rw [show ‖a‖ * ‖q‖ ^ 2 = (‖a‖ * ‖q‖) * ‖q‖ by ring]
  calc
    (‖a‖ * ‖q‖) * ‖q‖ ≤ (‖a‖ * ‖q‖) * 1 :=
      mul_le_mul_of_nonneg_left hqle
        (mul_nonneg (norm_nonneg a) (norm_nonneg q))
    _ = ‖a * q‖ := by rw [norm_mul]; ring
    _ < 1 := hsource.2

/-- Every finite denominator in the printed left series is nonzero. -/
theorem leftDenominatorAdmissible (a q : ℂ)
    (hsource : sourceDomain a q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0 :=
  finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-a * q ^ 2) (q ^ 2) (norm_aq_sq_lt_one a q hsource)
      (norm_q_sq_lt_one a q hsource) n

/-- Every finite denominator in the printed right series is nonzero. -/
theorem rightDenominatorAdmissible (a q : ℂ)
    (hsource : sourceDomain a q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-a * q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · simpa [norm_mul] using hsource.2
  · exact hsource.1

/-! ## Absolute convergence of the source series -/

/-- The left inverse finite products are uniformly bounded. -/
theorem exists_leftDenominator_inv_norm_bound (a q : ℂ)
    (hsource : sourceDomain a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch
        (-a * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C := by
  have hinf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-a * q ^ 2) (q ^ 2) (norm_aq_sq_lt_one a q hsource)
      (norm_q_sq_lt_one a q hsource)
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-a * q ^ 2) (q ^ 2) (norm_q_sq_lt_one a q hsource) hinf
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg
    (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC 0)

/-- The right inverse finite products are uniformly bounded. -/
theorem exists_rightDenominator_inv_norm_bound (a q : ℂ)
    (hsource : sourceDomain a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹‖ ≤ C := by
  have hinf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-a * q) q (by simpa [norm_mul] using hsource.2) hsource.1
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-a * q) q hsource.1 hinf
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg
    (RNotes.Upstream.finiteQPoch (-a * q) q 0)⁻¹).trans (hC 0)

/-- The printed left series converges absolutely. -/
theorem leftTerm_summable (a q : ℂ) (hsource : sourceDomain a q) :
    Summable (leftTerm a q) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_leftDenominator_inv_norm_bound a q hsource
  have hmajor : Summable (fun n : ℕ => C * ‖a * q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q)) hsource.2).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_pow]
  have hbase : ‖-a * q‖ = ‖a * q‖ := by
    rw [norm_mul, norm_neg, norm_mul]
  rw [hbase]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (pow_nonneg (norm_nonneg (a * q)) n))

/-- The printed right series converges absolutely. -/
theorem rightTerm_summable (a q : ℂ) (hsource : sourceDomain a q) :
    Summable (rightTerm a q) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_rightDenominator_inv_norm_bound a q hsource
  have hmajor : Summable (fun n : ℕ => C * ‖a * q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q)) hsource.2).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [rightTerm, div_eq_mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  have htri : n ≤ RNotesQseries.triangular n := by
    rw [← Entry_1_6_1.backwardTriangular_add]
    omega
  have hqpow : ‖q‖ ^ RNotesQseries.triangular n ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hsource.1.le htri
  rw [mul_pow]
  calc
    1 * ‖a‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
          ‖(RNotes.Upstream.finiteQPoch (-a * q) q n)⁻¹‖ ≤
        1 * ‖a‖ ^ n * ‖q‖ ^ n * C := by
      gcongr
      exact hC n
    _ = C * (‖a‖ ^ n * ‖q‖ ^ n) := by ring

/-! ## Reciprocal finite products as q-binomial series -/

/-- A finite reciprocal product is an analytic q-binomial series.  This is
the only infinite-series expansion used in the coefficient proof. -/
theorem reciprocal_finiteQPoch_eq_qBinomialSeries
    (z Q : ℂ) (n : ℕ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    1 / RNotes.Upstream.finiteQPoch z Q n =
      qBinomialSeries (Q ^ n) Q z := by
  have hproduct := qBinomialTheorem (Q ^ n) Q z hQ hz
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift z Q hQ n
  have hfinite := finiteQPoch_ne_zero_of_parameter_norm_lt_one z Q hz hQ n
  have htail : qPochhammerInfinity (z * Q ^ n) Q ≠ 0 := by
    have hzpow : ‖z * Q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hpow : ‖Q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg Q) hQ.le
      calc
        ‖z‖ * ‖Q‖ ^ n ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg z)
        _ = ‖z‖ := by ring
        _ < 1 := hz
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      (z * Q ^ n) Q hzpow hQ
  rw [hproduct]
  rw [show Q ^ n * z = z * Q ^ n by ring]
  rw [hsplit]
  field_simp [hfinite, htail]

/-! ## Uniform coefficients and the two double series -/

@[simp] theorem qBinomialCoefficient_one_succ (Q : ℂ) (m : ℕ) :
    qBinomialCoefficient 1 Q (m + 1) = 0 := by
  have hzero : RNotes.Upstream.finiteQPoch 1 Q (m + 1) = 0 := by
    rw [finiteQPoch_eq_prod_range]
    exact Finset.prod_eq_zero (i := 0)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (by simp)
  unfold qBinomialCoefficient
  rw [hzero]
  simp

/-- For a positive power parameter, a q-binomial coefficient is a quotient
of three Euler prefixes. -/
theorem power_qBinomialCoefficient_eq (Q : ℂ) (n m : ℕ)
    (hQ : ‖Q‖ < 1) :
    qBinomialCoefficient (Q ^ (n + 1)) Q m =
      RNotes.Upstream.finiteQPoch Q Q (n + m) *
        (RNotes.Upstream.finiteQPoch Q Q n)⁻¹ *
        (RNotes.Upstream.finiteQPoch Q Q m)⁻¹ := by
  have hn := finiteEulerPochhammer_ne_zero Q hQ n
  have hm := finiteEulerPochhammer_ne_zero Q hQ m
  have hsplit := finiteQPoch_add Q Q n m
  have hparameter : Q * Q ^ n = Q ^ (n + 1) := by rw [pow_succ']
  rw [hparameter] at hsplit
  unfold qBinomialCoefficient
  rw [hsplit]
  field_simp [hn, hm]

/-- The coefficients `(Q^n;Q)_m/(Q;Q)_m` have one bound uniform in both
indices.  This makes total-degree regrouping analytic rather than formal. -/
theorem exists_power_qBinomialCoefficient_norm_bound (Q : ℂ)
    (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      ‖qBinomialCoefficient (Q ^ n) Q m‖ ≤ C := by
  obtain ⟨A, hA⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound Q Q hQ
  have hinf := eulerPochhammerInfinity_ne_zero Q hQ
  obtain ⟨B, hB⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound Q Q hQ hinf
  have hA0 : 0 ≤ A :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch Q Q 0)).trans (hA 0)
  have hB0 : 0 ≤ B :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch Q Q 0)⁻¹).trans (hB 0)
  refine ⟨max 1 (A * B * B), by positivity, ?_⟩
  intro n m
  cases n with
  | zero =>
      cases m with
      | zero => simp
      | succ m => simp
  | succ n =>
      rw [power_qBinomialCoefficient_eq Q n m hQ]
      simp only [norm_mul]
      calc
        ‖RNotes.Upstream.finiteQPoch Q Q (n + m)‖ *
              ‖(RNotes.Upstream.finiteQPoch Q Q n)⁻¹‖ *
              ‖(RNotes.Upstream.finiteQPoch Q Q m)⁻¹‖ ≤
            A * B * B := by gcongr
              <;> first | exact hA _ | exact hB _
        _ ≤ max 1 (A * B * B) := le_max_right _ _

/-- The double series whose rows expand the normalized left series. -/
noncomputable def leftDoubleTerm (x q : ℂ) (n m : ℕ) : ℂ :=
  (-x) ^ n *
    qBinomialCoefficient ((q ^ 2) ^ n) (q ^ 2) m *
    (-x * q) ^ m

/-- The double series whose rows expand the normalized right series. -/
noncomputable def rightDoubleTerm (x q : ℂ) (n m : ℕ) : ℂ :=
  (-x) ^ n * q ^ Entry_1_6_1.backwardTriangular n *
    qBinomialCoefficient (q ^ n) q m * (-x) ^ m

/-- The left expansion is absolutely summable on `ℕ × ℕ`. -/
theorem leftDoubleTerm_summable (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (leftDoubleTerm x q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  obtain ⟨C, hC0, hC⟩ :=
    exists_power_qBinomialCoefficient_norm_bound (q ^ 2) hq2
  have hxgeom := summable_geometric_of_lt_one (norm_nonneg x) hx
  have hmajor : Summable (fun p : ℕ × ℕ =>
      C * ‖x‖ ^ p.1 * ‖x‖ ^ p.2) := by
    simpa [mul_assoc] using (hxgeom.mul_of_nonneg hxgeom
      (fun _ => pow_nonneg (norm_nonneg x) _)
      (fun _ => pow_nonneg (norm_nonneg x) _)).mul_left C
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  simp only [Function.uncurry_apply_pair, leftDoubleTerm, norm_mul,
    norm_pow, norm_neg]
  have hqpow : ‖q‖ ^ m ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [mul_pow]
  calc
    ‖x‖ ^ n *
          ‖qBinomialCoefficient ((q ^ 2) ^ n) (q ^ 2) m‖ *
          (‖x‖ ^ m * ‖q‖ ^ m) ≤
        ‖x‖ ^ n * C * (‖x‖ ^ m * 1) := by
      gcongr
      exact hC n m
    _ = C * ‖x‖ ^ n * ‖x‖ ^ m := by ring

/-- The right expansion is absolutely summable on `ℕ × ℕ`. -/
theorem rightDoubleTerm_summable (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (rightDoubleTerm x q)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_power_qBinomialCoefficient_norm_bound q hq
  have hxgeom := summable_geometric_of_lt_one (norm_nonneg x) hx
  have hmajor : Summable (fun p : ℕ × ℕ =>
      C * ‖x‖ ^ p.1 * ‖x‖ ^ p.2) := by
    simpa [mul_assoc] using (hxgeom.mul_of_nonneg hxgeom
      (fun _ => pow_nonneg (norm_nonneg x) _)
      (fun _ => pow_nonneg (norm_nonneg x) _)).mul_left C
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  simp only [Function.uncurry_apply_pair, rightDoubleTerm, norm_mul,
    norm_pow, norm_neg]
  have hqpow : ‖q‖ ^ Entry_1_6_1.backwardTriangular n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖x‖ ^ n * ‖q‖ ^ Entry_1_6_1.backwardTriangular n *
          ‖qBinomialCoefficient (q ^ n) q m‖ * ‖x‖ ^ m ≤
        ‖x‖ ^ n * 1 * C * ‖x‖ ^ m := by
      gcongr
      exact hC n m
    _ = C * ‖x‖ ^ n * ‖x‖ ^ m := by ring

/-! ## Row expansions -/

/-- One row of the left double series is one normalized left summand. -/
theorem leftRow_eq (x q : ℂ) (n : ℕ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    (∑' m : ℕ, leftDoubleTerm x q n m) =
      normalizedLeftTerm x q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hxq : ‖-x * q‖ < 1 := by
    rw [norm_mul, norm_neg]
    calc
      ‖x‖ * ‖q‖ ≤ ‖x‖ * 1 :=
        mul_le_mul_of_nonneg_left hq.le (norm_nonneg x)
      _ = ‖x‖ := by ring
      _ < 1 := hx
  have hreciprocal := reciprocal_finiteQPoch_eq_qBinomialSeries
    (-x * q) (q ^ 2) n hq2 hxq
  calc
    (∑' m : ℕ, leftDoubleTerm x q n m) =
        ∑' m : ℕ, (-x) ^ n *
          qBinomialTerm ((q ^ 2) ^ n) (q ^ 2) (-x * q) m := by
      apply tsum_congr
      intro m
      simp [leftDoubleTerm, qBinomialTerm, mul_assoc]
    _ = (-x) ^ n *
          qBinomialSeries ((q ^ 2) ^ n) (q ^ 2) (-x * q) := by
      rw [qBinomialSeries, tsum_mul_left]
    _ = normalizedLeftTerm x q n := by
      rw [← hreciprocal]
      unfold normalizedLeftTerm
      ring

/-- One row of the right double series is one normalized right summand. -/
theorem rightRow_eq (x q : ℂ) (n : ℕ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    (∑' m : ℕ, rightDoubleTerm x q n m) =
      normalizedRightTerm x q n := by
  have hreciprocal := reciprocal_finiteQPoch_eq_qBinomialSeries
    (-x) q n hq (by simpa using hx)
  calc
    (∑' m : ℕ, rightDoubleTerm x q n m) =
        ∑' m : ℕ,
          ((-x) ^ n * q ^ Entry_1_6_1.backwardTriangular n) *
            qBinomialTerm (q ^ n) q (-x) m := by
      apply tsum_congr
      intro m
      simp [rightDoubleTerm, qBinomialTerm, mul_assoc]
    _ = ((-x) ^ n * q ^ Entry_1_6_1.backwardTriangular n) *
          qBinomialSeries (q ^ n) q (-x) := by
      rw [qBinomialSeries, tsum_mul_left]
    _ = normalizedRightTerm x q n := by
      rw [← hreciprocal]
      unfold normalizedRightTerm
      ring

/-! ## Total-degree coefficients -/

/-- Positive power parameters turn analytic q-binomial coefficients into
Gaussian binomial coefficients. -/
theorem power_qBinomialCoefficient_eq_gaussian (Q : ℂ) (r m : ℕ)
    (hQ : ‖Q‖ < 1) :
    qBinomialCoefficient (Q ^ (r + 1)) Q m =
      RNotes.Upstream.gaussianBinomial Q (r + m) m := by
  have hr := finiteEulerPochhammer_ne_zero Q hQ r
  have hm := finiteEulerPochhammer_ne_zero Q hQ m
  have hgauss := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
    Q (r + m) m (by omega)
  have hgauss' :
      RNotes.Upstream.gaussianBinomial Q (r + m) m *
          RNotes.Upstream.finiteQPoch Q Q m *
          RNotes.Upstream.finiteQPoch Q Q r =
        RNotes.Upstream.finiteQPoch Q Q (r + m) := by
    simpa only [Nat.add_sub_cancel_right,
      RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  rw [power_qBinomialCoefficient_eq Q r m hQ]
  field_simp [hr, hm]
  linear_combination -hgauss'

/-- The finite coefficient arising from the right double series. -/
noncomputable def rightFiniteSum (q : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    q ^ RNotesQseries.triangular j *
      RNotes.Upstream.gaussianBinomial q k j

/-- The finite q-binomial theorem evaluates the right coefficient by the
same product as Gauss's finite identity. -/
theorem rightFiniteSum_eq_finiteProduct (q : ℂ) (k : ℕ) :
    rightFiniteSum q k = RNotes.Upstream.finiteQPoch (-q) q k := by
  have hexpansion := RNotes.Upstream.finiteQPoch_qBinomialExpansion
    q (-q) k
  rw [rightFiniteSum, hexpansion]
  apply Finset.sum_congr rfl
  intro j hj
  have hback : j * (j - 1) / 2 = Entry_1_6_1.backwardTriangular j := rfl
  have hnegpow : (-q) ^ j = (-1 : ℂ) ^ j * q ^ j := by
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow]
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  have hqsplit : q ^ RNotesQseries.triangular j =
      q ^ Entry_1_6_1.backwardTriangular j * q ^ j := by
    rw [← pow_add, Entry_1_6_1.backwardTriangular_add]
  rw [hback]
  calc
    q ^ RNotesQseries.triangular j *
          RNotes.Upstream.gaussianBinomial q k j =
        RNotes.Upstream.gaussianBinomial q k j *
          q ^ Entry_1_6_1.backwardTriangular j * q ^ j := by
      rw [hqsplit]
      ring
    _ = RNotes.Upstream.gaussianBinomial q k j *
          q ^ Entry_1_6_1.backwardTriangular j *
          (-1 : ℂ) ^ j * (-q) ^ j := by
      rw [hnegpow]
      calc
        RNotes.Upstream.gaussianBinomial q k j *
              q ^ Entry_1_6_1.backwardTriangular j * q ^ j =
            (RNotes.Upstream.gaussianBinomial q k j *
              q ^ Entry_1_6_1.backwardTriangular j * q ^ j) * 1 := by ring
        _ = (RNotes.Upstream.gaussianBinomial q k j *
              q ^ Entry_1_6_1.backwardTriangular j * q ^ j) *
              ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by rw [hsign]
        _ = _ := by ring

/-- The common coefficient of total degree `k`; the positive degrees are
the finite products isolated in Entries 1.5.1 and 1.6.4. -/
noncomputable def commonTerm (x q : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (-x) ^ (k + 1) *
      RNotes.Upstream.finiteQPoch (-q) q k

/-- A positive-degree left double term, written in Gaussian form. -/
theorem leftDoubleTerm_totalDegree (x q : ℂ) (k m : ℕ)
    (hq : ‖q‖ < 1) (hmk : m ≤ k) :
    leftDoubleTerm x q (k + 1 - m) m =
      (-x) ^ (k + 1) * q ^ m *
        RNotes.Upstream.gaussianBinomial (q ^ 2) k m := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hindex : k + 1 - m = (k - m) + 1 := by omega
  unfold leftDoubleTerm
  rw [hindex,
    power_qBinomialCoefficient_eq_gaussian (q ^ 2) (k - m) m hq2]
  rw [show k - m + m = k by omega, mul_pow]
  have hpow : (-x) ^ (k - m + 1) * (-x) ^ m =
      (-x) ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (-x) ^ (k - m + 1) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) k m *
          ((-x) ^ m * q ^ m) =
        ((-x) ^ (k - m + 1) * (-x) ^ m) * q ^ m *
          RNotes.Upstream.gaussianBinomial (q ^ 2) k m := by ring
    _ = (-x) ^ (k + 1) * q ^ m *
          RNotes.Upstream.gaussianBinomial (q ^ 2) k m := by rw [hpow]

/-- A positive-degree right double term, written in Gaussian form. -/
theorem rightDoubleTerm_totalDegree (x q : ℂ) (k m : ℕ)
    (hq : ‖q‖ < 1) (hmk : m ≤ k) :
    rightDoubleTerm x q (k + 1 - m) m =
      (-x) ^ (k + 1) *
        (q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
          RNotes.Upstream.gaussianBinomial q k m) := by
  have hindex : k + 1 - m = (k - m) + 1 := by omega
  unfold rightDoubleTerm
  rw [hindex, power_qBinomialCoefficient_eq_gaussian q (k - m) m hq]
  rw [show k - m + m = k by omega]
  have hpow : (-x) ^ (k - m + 1) * (-x) ^ m =
      (-x) ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (-x) ^ (k - m + 1) *
          q ^ Entry_1_6_1.backwardTriangular (k - m + 1) *
          RNotes.Upstream.gaussianBinomial q k m * (-x) ^ m =
        ((-x) ^ (k - m + 1) * (-x) ^ m) *
          (q ^ Entry_1_6_1.backwardTriangular (k - m + 1) *
            RNotes.Upstream.gaussianBinomial q k m) := by ring
    _ = (-x) ^ (k + 1) *
          (q ^ Entry_1_6_1.backwardTriangular (k - m + 1) *
            RNotes.Upstream.gaussianBinomial q k m) := by rw [hpow]

/-- Reflection converts the right total-degree coefficient to its standard
finite q-binomial order. -/
theorem reflectedRightFiniteSum (q : ℂ) (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1),
        q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
          RNotes.Upstream.gaussianBinomial q k m) =
      rightFiniteSum q k := by
  let f : ℕ → ℂ := fun m =>
    q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
      RNotes.Upstream.gaussianBinomial q k m
  calc
    (∑ m ∈ Finset.range (k + 1),
        q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
          RNotes.Upstream.gaussianBinomial q k m) =
        ∑ j ∈ Finset.range (k + 1), f (k - j) := by
      first | exact (Finset.sum_range_reflect f (k + 1)).symm | (have hsimpa_aux := (Finset.sum_range_reflect f (k + 1)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Finset.sum_range_reflect f (k + 1)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta f; simpa only [f] using (Finset.sum_range_reflect f (k + 1)).symm) | simpa only [f] using (Finset.sum_range_reflect f (k + 1)).symm
    _ = ∑ j ∈ Finset.range (k + 1),
          q ^ RNotesQseries.triangular j *
            RNotes.Upstream.gaussianBinomial q k j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := by
        simpa using (Finset.mem_range.mp hj)
      have hsymm := RNotes.Upstream.gaussianBinomial_symm q k j hjk
      have hsub : k + 1 - (k - j) = j + 1 := by omega
      have htri : Entry_1_6_1.backwardTriangular (j + 1) =
          RNotesQseries.triangular j := by
        simp [Entry_1_6_1.backwardTriangular,
          RNotesQseries.triangular, Nat.mul_comm]
      simp only [f, hsub, htri]
      rw [hsymm]
    _ = rightFiniteSum q k := by rfl

/-- Every left antidiagonal evaluates to the common coefficient. -/
theorem leftAntidiagonalSum_eq_common (x q : ℂ) (k : ℕ)
    (hq : ‖q‖ < 1) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      leftDoubleTerm x q p.1 p.2) = commonTerm x q k := by
  cases k with
  | zero =>
      simp [commonTerm, leftDoubleTerm]
  | succ k =>
      let f : ℕ × ℕ → ℂ := fun p => leftDoubleTerm x q p.1 p.2
      calc
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
            leftDoubleTerm x q p.1 p.2) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
              leftDoubleTerm x q p.2 p.1 := by
          first | exact (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm
                | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux)
                | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux)
                | (delta f; simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm)
                | simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm
        _ = ∑ m ∈ Finset.range (k + 2),
              leftDoubleTerm x q (k + 1 - m) m := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ = ∑ m ∈ Finset.range (k + 1),
              leftDoubleTerm x q (k + 1 - m) m := by
          rw [Finset.sum_range_succ]
          simp [leftDoubleTerm]
        _ = ∑ m ∈ Finset.range (k + 1),
              (-x) ^ (k + 1) * q ^ m *
                RNotes.Upstream.gaussianBinomial (q ^ 2) k m := by
          apply Finset.sum_congr rfl
          intro m hm
          exact leftDoubleTerm_totalDegree x q k m hq
            (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
        _ = (-x) ^ (k + 1) * Entry_1_5_1.gaussFiniteSum q k := by
          rw [Entry_1_5_1.gaussFiniteSum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          ring
        _ = commonTerm x q (k + 1) := by
          rw [Entry_1_5_1.gaussFiniteSum_eq_finiteProduct]
          rfl

/-- Every right antidiagonal evaluates to the same common coefficient. -/
theorem rightAntidiagonalSum_eq_common (x q : ℂ) (k : ℕ)
    (hq : ‖q‖ < 1) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      rightDoubleTerm x q p.1 p.2) = commonTerm x q k := by
  cases k with
  | zero =>
      simp [commonTerm, rightDoubleTerm,
        Entry_1_6_1.backwardTriangular]
  | succ k =>
      let f : ℕ × ℕ → ℂ := fun p => rightDoubleTerm x q p.1 p.2
      calc
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
            rightDoubleTerm x q p.1 p.2) =
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
              rightDoubleTerm x q p.2 p.1 := by
          first | exact (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm
                | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm; simp only [f] at hsimpa_aux; exact hsimpa_aux)
                | (have hsimpa_aux := (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm; simp only [f] at hsimpa_aux ⊢; exact hsimpa_aux)
                | (delta f; simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm)
                | simpa only [f] using (Finset.Nat.sum_antidiagonal_swap (n := k + 1) (f := f)).symm
        _ = ∑ m ∈ Finset.range (k + 2),
              rightDoubleTerm x q (k + 1 - m) m := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ = ∑ m ∈ Finset.range (k + 1),
              rightDoubleTerm x q (k + 1 - m) m := by
          rw [Finset.sum_range_succ]
          simp [rightDoubleTerm]
        _ = ∑ m ∈ Finset.range (k + 1),
              (-x) ^ (k + 1) *
                (q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
                  RNotes.Upstream.gaussianBinomial q k m) := by
          apply Finset.sum_congr rfl
          intro m hm
          exact rightDoubleTerm_totalDegree x q k m hq
            (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
        _ = (-x) ^ (k + 1) *
              (∑ m ∈ Finset.range (k + 1),
                q ^ Entry_1_6_1.backwardTriangular (k + 1 - m) *
                  RNotes.Upstream.gaussianBinomial q k m) := by
          rw [Finset.mul_sum]
        _ = (-x) ^ (k + 1) * rightFiniteSum q k := by
          rw [reflectedRightFiniteSum]
        _ = commonTerm x q (k + 1) := by
          rw [rightFiniteSum_eq_finiteProduct]
          rfl

/-! ## Regrouping and assembly -/

/-- Regroup the left double series by total degree. -/
theorem leftDoubleSeries_eq_commonSeries (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2) =
      ∑' k : ℕ, commonTerm x q k := by
  have hdouble := leftDoubleTerm_summable x q hx hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      leftDoubleTerm x q (y.2 : ℕ × ℕ).1 (y.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2) =
        ∑' y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          leftDoubleTerm x q (y.2 : ℕ × ℕ).1
            (y.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => leftDoubleTerm x q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          leftDoubleTerm x q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          leftDoubleTerm x q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => leftDoubleTerm x q p.1 p.2)
    _ = ∑' k : ℕ, commonTerm x q k := by
      exact tsum_congr fun k => leftAntidiagonalSum_eq_common x q k hq

/-- Regroup the right double series by total degree. -/
theorem rightDoubleSeries_eq_commonSeries (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2) =
      ∑' k : ℕ, commonTerm x q k := by
  have hdouble := rightDoubleTerm_summable x q hx hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      rightDoubleTerm x q (y.2 : ℕ × ℕ).1 (y.2 : ℕ × ℕ).2) :=
    e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2) =
        ∑' y : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          rightDoubleTerm x q (y.2 : ℕ × ℕ).1
            (y.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => rightDoubleTerm x q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          rightDoubleTerm x q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          rightDoubleTerm x q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => rightDoubleTerm x q p.1 p.2)
    _ = ∑' k : ℕ, commonTerm x q k := by
      exact tsum_congr fun k => rightAntidiagonalSum_eq_common x q k hq

/-- The normalized left series is the iterated left double sum. -/
theorem normalizedLeftSeries_eq_doubleSeries (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    normalizedLeftSeries x q =
      ∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2 := by
  have hdouble := leftDoubleTerm_summable x q hx hq
  have hiter :
      HasSum (fun n : ℕ => ∑' m : ℕ, leftDoubleTerm x q n m)
        (∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [normalizedLeftSeries]
  calc
    (∑' n : ℕ, normalizedLeftTerm x q n) =
        ∑' n : ℕ, ∑' m : ℕ, leftDoubleTerm x q n m := by
      exact tsum_congr fun n => (leftRow_eq x q n hx hq).symm
    _ = ∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2 := hiter.tsum_eq

/-- The normalized right series is the iterated right double sum. -/
theorem normalizedRightSeries_eq_doubleSeries (x q : ℂ)
    (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    normalizedRightSeries x q =
      ∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2 := by
  have hdouble := rightDoubleTerm_summable x q hx hq
  have hiter :
      HasSum (fun n : ℕ => ∑' m : ℕ, rightDoubleTerm x q n m)
        (∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [normalizedRightSeries]
  calc
    (∑' n : ℕ, normalizedRightTerm x q n) =
        ∑' n : ℕ, ∑' m : ℕ, rightDoubleTerm x q n m := by
      exact tsum_congr fun n => (rightRow_eq x q n hx hq).symm
    _ = ∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2 := hiter.tsum_eq

/-- The elementary coefficient proof in the normalized variable. -/
theorem normalizedIdentity (x q : ℂ) (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) :
    normalizedLeftSeries x q = normalizedRightSeries x q := by
  calc
    normalizedLeftSeries x q =
        ∑' p : ℕ × ℕ, leftDoubleTerm x q p.1 p.2 :=
      normalizedLeftSeries_eq_doubleSeries x q hx hq
    _ = ∑' k : ℕ, commonTerm x q k :=
      leftDoubleSeries_eq_commonSeries x q hx hq
    _ = ∑' p : ℕ × ℕ, rightDoubleTerm x q p.1 p.2 :=
      (rightDoubleSeries_eq_commonSeries x q hx hq).symm
    _ = normalizedRightSeries x q :=
      (normalizedRightSeries_eq_doubleSeries x q hx hq).symm

/-! ## Return to the printed variables -/

theorem leftTerm_eq_normalized (a q : ℂ) (n : ℕ) :
    leftTerm a q n = normalizedLeftTerm (a * q) q n := by
  unfold leftTerm normalizedLeftTerm
  congr 2 <;> ring

theorem rightTerm_eq_normalized (a q : ℂ) (n : ℕ) :
    rightTerm a q n = normalizedRightTerm (a * q) q n := by
  unfold rightTerm normalizedRightTerm
  have hbase : (-(a * q)) ^ n =
      (-1 : ℂ) ^ n * a ^ n * q ^ n := by
    rw [show -(a * q) = (-1 : ℂ) * a * q by ring,
      mul_pow, mul_pow]
  have hq : q ^ n * q ^ Entry_1_6_1.backwardTriangular n =
      q ^ RNotesQseries.triangular n := by
    rw [← pow_add]
    congr 1
    rw [Nat.add_comm, Entry_1_6_1.backwardTriangular_add]
  rw [show (-a * q) = -(a * q) by ring]
  congr 1
  rw [hbase, ← hq]
  ring

theorem leftSeries_eq_normalized (a q : ℂ) :
    leftSeries a q = normalizedLeftSeries (a * q) q := by
  rw [leftSeries, normalizedLeftSeries]
  exact tsum_congr (leftTerm_eq_normalized a q)

theorem rightSeries_eq_normalized (a q : ℂ) :
    rightSeries a q = normalizedRightSeries (a * q) q := by
  rw [rightSeries, normalizedRightSeries]
  exact tsum_congr (rightTerm_eq_normalized a q)

/-- Entry 1.6.4, proved by absolutely convergent coefficient extraction and
the reusable Gauss finite identity from Entry 1.5.1. -/
theorem identity (a q : ℂ) (hsource : sourceDomain a q) : statement a q := by
  rw [statement, leftSeries_eq_normalized, rightSeries_eq_normalized]
  exact normalizedIdentity (a * q) q hsource.2 hsource.1

/-- The formal theorem is the literal printed quotient identity; its source
hypothesis already proves all denominator regularity and convergence facts. -/
theorem relationToSource (a q : ℂ) (hsource : sourceDomain a q) :
    leftSeries a q = rightSeries a q :=
  identity a q hsource

end RNotes.PartII.Chapter01.Entry_1_6_4


