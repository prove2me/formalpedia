-- Prove2me | Definitions.hex_1f.hex_2a.Def_RNotes_PartII_Chapter01_Entry_1_7_4
-- name    : RNotes_PartII_Chapter01_Entry_1_7_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:23:12.484337+00:00
-- url     : https://prove2.me/theorems/1f2ac3ce-7a50-5341-bd0d-b5d2ebfd91b4
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_4
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_4 of the rnote repository at 163a232e.

import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.4

Entry 1.7.4, notebook page 34, states

    sum n>=0 (-1;q^2)_n q^(n(n+1)/2) /
        ((q;q)_n (q;q^2)_n) = phi(-q^4) / phi(-q).

The source obtains a parameter identity from the `h = 2` Heine
transformation and then puts `t = -1`.  There is a genuine analytic step
hidden in that last phrase: the intermediate series

    sum n>=0 t^n / (q^4;q^4)_n

is only convergent for `|t| < 1` and diverges at `t = -1`.

We retain the source's elementary transformation but make the boundary step
explicit.  On `|t| < 1`, an absolutely summable double series is evaluated by
rows and columns.  Its row evaluation is the geometric q-binomial series;
its column evaluation is the product-tail continuation of the source series.
We then approach `-1` along an explicit real radial sequence and use dominated
convergence.  Thus no divergent series is ever assigned a value, and the
source's informal substitution is recovered as an Abel boundary limit.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_4

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.4. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-1) (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) n)

/-- The series printed on the left of Entry 1.7.4. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.4 in the notation used elsewhere in the formalization. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Entry_1_4_9.phiNeg (q ^ 4) / Entry_1_4_9.phiNeg q

/-- The product form reached before the final theta-product simplification. -/
noncomputable def productStatement (q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) * leftSeries q =
    qPochhammerInfinity (-q) q *
      qPochhammerInfinity (-q ^ 2) (q ^ 4)

/-! ## A denominator-free parameter family -/

/--
After multiplication by `(-t*q;q^2)_infinity`, the varying finite
denominator in (1.7.12) becomes the shifted product tail below.
-/
noncomputable def parameterTerm (t q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch t (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
      RNotes.Upstream.finiteQPoch q q n *
    qPochhammerInfinity ((-t * q) * (q ^ 2) ^ n) (q ^ 2)

noncomputable def parameterSeries (t q : ℂ) : ℂ :=
  ∑' n : ℕ, parameterTerm t q n

/-- The elementary geometric series which occurs in the row evaluation. -/
noncomputable def geometricTerm (t q : ℂ) (n : ℕ) : ℂ :=
  t ^ n / RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

noncomputable def geometricSeries (t q : ℂ) : ℂ :=
  ∑' n : ℕ, geometricTerm t q n

/-! ## The source transformation as an absolutely summable double series -/

/--
The endpoint `b = 0` kernel behind the source's Heine specialization.  The
mixed factor has norm at most one, so the two one-variable absolute
convergence estimates suffice on `|t| < 1`.
-/
noncomputable def doubleTerm (t q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-q) (q ^ 2) t n *
    Entry_1_4_6.eulerParameterTerm q 1 m * (q ^ 2) ^ (n * m)

theorem doubleTerm_summable (t q : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm t q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hfirst := qBinomialSeries_summable (-q) (q ^ 2) t hq2 ht
  have hsecond := Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm (-q) (q ^ 2) t p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q 1 p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (qBinomialTerm (-q) (q ^ 2) t n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q 1 m))))

theorem doubleTerm_eq_row (t q : ℂ) (n m : ℕ) :
    doubleTerm t q n m =
      qBinomialTerm (-q) (q ^ 2) t n *
        Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  simp only [one_pow]
  rw [pow_mul]
  ring

theorem row_eq (t q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    (∑' m : ℕ, doubleTerm t q n m) =
      qBinomialTerm (-q) (q ^ 2) t n *
        qPochhammerInfinity (-q * (q ^ 2) ^ n) q := by
  calc
    (∑' m : ℕ, doubleTerm t q n m) =
        ∑' m : ℕ, qBinomialTerm (-q) (q ^ 2) t n *
          Entry_1_4_6.eulerParameterTerm q ((q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_row t q n)
    _ = qBinomialTerm (-q) (q ^ 2) t n *
          Entry_1_4_6.eulerParameterSeries q ((q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-q) (q ^ 2) t n *
          qPochhammerInfinity (-q * (q ^ 2) ^ n) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((q ^ 2) ^ n) hq]
      congr 2
      ring

/-- The finite denominator in the row evaluation is `(q^4;q^4)_n`. -/
theorem finite_row_denominator (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
  have h := Entry_1_4_6.finitePoch_mul_neg (q ^ 2) (q ^ 2) n
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  exact h

/-- A row is the global product `(-q;q)_infinity` times one geometric term. -/
theorem row_eq_product_geometricTerm (t q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    (∑' m : ℕ, doubleTerm t q n m) =
      qPochhammerInfinity (-q) q * geometricTerm t q n := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) q hq (2 * n)
  have hparity := Entry_1_4_6.finitePoch_even_odd (-q) q n
  have hparity' :
      RNotes.Upstream.finiteQPoch (-q) q (2 * n) =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n := by
    simpa [pow_two] using hparity
  have htail : -q * (q ^ 2) ^ n = -q * q ^ (2 * n) := by
    rw [pow_mul]
  have hEuler2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hEuler4 :
      RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 4)
      (by simpa [show q ^ 4 = (q ^ 2) ^ 2 by ring] using
        Heine.norm_sq_lt_one (q ^ 2) hq2) n
  have hneg2 : RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n ≠ 0 := by
    intro hz
    have hpair := finite_row_denominator q n
    rw [hz, mul_zero] at hpair
    exact hEuler4 hpair.symm
  rw [row_eq t q n hq, hsplit]
  unfold qBinomialTerm qBinomialCoefficient geometricTerm
  rw [hparity', htail]
  field_simp [hEuler2, hEuler4, hneg2]
  rw [← finite_row_denominator q n]
  ring

theorem doubleTerm_eq_column (t q : ℂ) (n m : ℕ) :
    doubleTerm t q n m =
      Entry_1_4_6.eulerParameterTerm q 1 m *
        qBinomialTerm (-q) (q ^ 2) (t * (q ^ 2) ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Multiplication by `(t;q^2)_infinity` evaluates one column. -/
theorem product_mul_column (t q : ℂ) (m : ℕ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' n : ℕ, doubleTerm t q n m) =
      parameterTerm t q m := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have harg : ‖t * (q ^ 2) ^ m‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hp : ‖q ^ 2‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
    calc
      ‖t‖ * ‖q ^ 2‖ ^ m ≤ ‖t‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg t)
      _ = ‖t‖ := by ring
      _ < 1 := ht
  have hseries := qBinomialTheorem_crossMultiplied
    (-q) (q ^ 2) (t * (q ^ 2) ^ m) hq2 harg
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    t (q ^ 2) hq2 m
  calc
    qPochhammerInfinity t (q ^ 2) *
          (∑' n : ℕ, doubleTerm t q n m) =
        qPochhammerInfinity t (q ^ 2) *
          (Entry_1_4_6.eulerParameterTerm q 1 m *
            qBinomialSeries (-q) (q ^ 2) (t * (q ^ 2) ^ m)) := by
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      exact tsum_congr fun n => doubleTerm_eq_column t q n m
    _ = parameterTerm t q m := by
      rw [hsplit]
      unfold Entry_1_4_6.eulerParameterTerm parameterTerm
      rw [div_eq_mul_inv, div_eq_mul_inv]
      simp only [one_pow, one_mul]
      have hseries' :
          qPochhammerInfinity (t * (q ^ 2) ^ m) (q ^ 2) *
              qBinomialSeries (-q) (q ^ 2) (t * (q ^ 2) ^ m) =
            qPochhammerInfinity ((-t * q) * (q ^ 2) ^ m) (q ^ 2) := by
        convert hseries using 1 <;> (try rfl) <;> ring
      calc
        RNotes.Upstream.finiteQPoch t (q ^ 2) m *
              qPochhammerInfinity (t * (q ^ 2) ^ m) (q ^ 2) *
              (q ^ RNotesQseries.triangular m *
                (RNotes.Upstream.finiteQPoch q q m)⁻¹ *
                qBinomialSeries (-q) (q ^ 2) (t * (q ^ 2) ^ m)) =
            RNotes.Upstream.finiteQPoch t (q ^ 2) m *
              q ^ RNotesQseries.triangular m *
              (RNotes.Upstream.finiteQPoch q q m)⁻¹ *
              (qPochhammerInfinity (t * (q ^ 2) ^ m) (q ^ 2) *
                qBinomialSeries (-q) (q ^ 2)
                  (t * (q ^ 2) ^ m)) := by ring
        _ = RNotes.Upstream.finiteQPoch t (q ^ 2) m *
              q ^ RNotesQseries.triangular m *
              (RNotes.Upstream.finiteQPoch q q m)⁻¹ *
              qPochhammerInfinity ((-t * q) * (q ^ 2) ^ m) (q ^ 2) := by
          rw [hseries']

theorem parameterSeries_eq_product_mul_geometricSeries
    (t q : ℂ) (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    parameterSeries t q =
      qPochhammerInfinity t (q ^ 2) *
        qPochhammerInfinity (-q) q * geometricSeries t q := by
  have hdouble := doubleTerm_summable t q hq ht
  calc
    parameterSeries t q =
        qPochhammerInfinity t (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm t q n m) := by
      rw [parameterSeries, ← tsum_mul_left]
      exact tsum_congr fun m => (product_mul_column t q m hq ht).symm
    _ = qPochhammerInfinity t (q ^ 2) *
          (∑' n : ℕ, ∑' m : ℕ, doubleTerm t q n m) := by
      rw [hdouble.tsum_comm]
    _ = qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity (-q) q * geometricSeries t q) := by
      congr 1
      rw [geometricSeries, ← tsum_mul_left]
      exact tsum_congr fun n => row_eq_product_geometricTerm t q n hq
    _ = qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (-q) q * geometricSeries t q := by ring

/-- The row-side geometric series is evaluated without leaving `|t| < 1`. -/
theorem product_mul_geometricSeries (t q : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    qPochhammerInfinity t (q ^ 2) * geometricSeries t q =
      qPochhammerInfinity (t * q ^ 2) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    simpa [show q ^ 4 = (q ^ 2) ^ 2 by ring] using
      Heine.norm_sq_lt_one (q ^ 2) hq2
  have hbinomial := qBinomialTheorem_crossMultiplied 0 (q ^ 4) t hq4 ht
  have hzero : qPochhammerInfinity (0 * t) (q ^ 4) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  have hgeo : qBinomialSeries 0 (q ^ 4) t = geometricSeries t q := by
    apply tsum_congr
    intro n
    unfold qBinomialTerm qBinomialCoefficient geometricTerm
    rw [Entry_1_3_2.finiteQPoch_zero_parameter]
    ring
  rw [hzero, hgeo] at hbinomial
  have hsplit := qPochhammerInfinity_even_odd t (q ^ 2) hq2
  have hsplit' :
      qPochhammerInfinity t (q ^ 2) =
        qPochhammerInfinity t (q ^ 4) *
          qPochhammerInfinity (t * q ^ 2) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hsplit
  calc
    qPochhammerInfinity t (q ^ 2) * geometricSeries t q =
        (qPochhammerInfinity t (q ^ 4) * geometricSeries t q) *
          qPochhammerInfinity (t * q ^ 2) (q ^ 4) := by
      rw [hsplit']
      ring
    _ = qPochhammerInfinity (t * q ^ 2) (q ^ 4) := by
      rw [hbinomial, one_mul]

/-- Equation (1.7.12) in its denominator-free product-tail form. -/
theorem localParameterIdentity (t q : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    parameterSeries t q =
      qPochhammerInfinity (-q) q *
        qPochhammerInfinity (t * q ^ 2) (q ^ 4) := by
  rw [parameterSeries_eq_product_mul_geometricSeries t q hq ht]
  rw [show qPochhammerInfinity t (q ^ 2) *
      qPochhammerInfinity (-q) q * geometricSeries t q =
    qPochhammerInfinity (-q) q *
      (qPochhammerInfinity t (q ^ 2) * geometricSeries t q) by ring]
  rw [product_mul_geometricSeries t q hq ht]

/-! ## The Abel boundary limit `t -> -1` -/

/-- A concrete real radial sequence inside the open unit disk. -/
noncomputable def boundaryParameter (N : ℕ) : ℂ :=
  -((1 - (1 / 2 : ℝ) ^ N : ℝ) : ℂ)

theorem boundaryParameter_norm_lt_one (N : ℕ) :
    ‖boundaryParameter N‖ < 1 := by
  have hp0 : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hp1 : (1 / 2 : ℝ) ^ N ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : 0 < (1 / 2 : ℝ) ^ N := by positivity
  rw [boundaryParameter, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  linarith

theorem boundaryParameter_norm_le_one (N : ℕ) :
    ‖boundaryParameter N‖ ≤ 1 :=
  (boundaryParameter_norm_lt_one N).le

theorem tendsto_boundaryParameter :
    Tendsto boundaryParameter atTop (𝓝 (-1)) := by
  have hp :
      Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  have hr :
      Tendsto (fun N : ℕ => 1 - (1 / 2 : ℝ) ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp
  have hc :
      Tendsto
        (fun N : ℕ => (((1 - (1 / 2 : ℝ) ^ N : ℝ)) : ℂ))
        atTop (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hr
  change Tendsto
    (fun N : ℕ => -((((1 - (1 / 2 : ℝ) ^ N : ℝ)) : ℂ)))
      atTop (𝓝 (-(1 : ℂ)))
  exact hc.neg

/-- Finite q-Pochhammers are continuous in their parameter. -/
theorem tendsto_finiteQPoch_parameter
    {u : ℕ → ℂ} {z Q : ℂ} (hu : Tendsto u atTop (𝓝 z)) (n : ℕ) :
    Tendsto (fun N : ℕ => RNotes.Upstream.finiteQPoch (u N) Q n)
      atTop (𝓝 (RNotes.Upstream.finiteQPoch z Q n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ]
      apply ih.mul
      simpa using tendsto_const_nhds.sub (hu.mul_const (Q ^ n))

/-- Infinite q-Pochhammer products are continuous in their parameter.  The
proof reuses Euler's entire product series. -/
theorem tendsto_qPochhammerInfinity_parameter
    {u : ℕ → ℂ} {z c Q : ℂ}
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun N : ℕ => qPochhammerInfinity (c * u N) Q)
      atTop (𝓝 (qPochhammerInfinity (c * z) Q)) := by
  have harg :
      Tendsto (fun N : ℕ => -(c * u N) / Q) atTop
        (𝓝 (-(c * z) / Q)) := by
    exact (hu.const_mul c).neg.div_const Q
  have heuler :=
    ((Entry_1_4_6.differentiable_eulerParameterSeries Q hQ).continuous.tendsto
      (-(c * z) / Q)).comp harg
  have hrewrite : ∀ w : ℂ,
      Entry_1_4_6.eulerParameterSeries Q (-(c * w) / Q) =
        qPochhammerInfinity (c * w) Q := by
    intro w
    rw [Entry_1_4_6.eulerParameterSeries_eq_product
      Q (-(c * w) / Q) hQ]
    congr 1
    field_simp [hQ0]
  have hfun :
      (fun N : ℕ => qPochhammerInfinity (c * u N) Q) =
        Entry_1_4_6.eulerParameterSeries Q ∘
          (fun N : ℕ => -(c * u N) / Q) := by
    funext N
    exact (hrewrite (u N)).symm
  rw [hfun]
  rw [← hrewrite z]
  exact heuler

theorem tendsto_parameterTerm_boundary (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    Tendsto (fun N : ℕ => parameterTerm (boundaryParameter N) q n)
      atTop (𝓝 (parameterTerm (-1) q n)) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hfinite := tendsto_finiteQPoch_parameter
    (Q := q ^ 2) tendsto_boundaryParameter n
  have hproduct := tendsto_qPochhammerInfinity_parameter
    (Q := q ^ 2) (c := -q * (q ^ 2) ^ n)
    hq2 hq20 tendsto_boundaryParameter
  have hproduct' :
      Tendsto
        (fun N : ℕ => qPochhammerInfinity
          ((-boundaryParameter N * q) * (q ^ 2) ^ n) (q ^ 2))
        atTop
        (𝓝 (qPochhammerInfinity ((-(-1) * q) * (q ^ 2) ^ n)
          (q ^ 2))) := by
    convert hproduct using 1 <;> (try rfl)
    · funext N
      congr 1
      ring
    · congr 1
      ring
  unfold parameterTerm
  simpa only using
    ((hfinite.mul_const (q ^ RNotesQseries.triangular n)).div_const
      (RNotes.Upstream.finiteQPoch q q n)).mul hproduct'

/-- A uniform bound for every shifted product tail when `|t| <= 1`. -/
theorem exists_parameterProduct_norm_bound (q : ℂ)
    (hq : chapterDomain q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℂ) (n : ℕ), ‖t‖ ≤ 1 →
      ‖qPochhammerInfinity ((-t * q) * (q ^ 2) ^ n) (q ^ 2)‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_7_1.exists_pochDiskMajorant_bound (-q) (q ^ 2) 1 hq2
  have hC0 : 0 ≤ C :=
    (Entry_1_7_1.pochDiskMajorant_nonneg (-q) (q ^ 2) 1 0).trans
      (hC 0)
  refine ⟨C, hC0, fun t n ht => ?_⟩
  have hqpow : ‖q ^ 2‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  have hz : ‖t * (q ^ 2) ^ n‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖t‖ * ‖q ^ 2‖ ^ n ≤ 1 * ‖q ^ 2‖ ^ n :=
        mul_le_mul_of_nonneg_right ht
          (pow_nonneg (norm_nonneg (q ^ 2)) n)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hqpow (by norm_num)
      _ = 1 := by ring
  have hfinite : ∀ k : ℕ,
      ‖RNotes.Upstream.finiteQPoch
          ((t * (q ^ 2) ^ n) * (-q)) (q ^ 2) k‖ ≤ C := by
    intro k
    exact
      (Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
        (-q) (q ^ 2) (t * (q ^ 2) ^ n) 1 (by norm_num) hz k).trans
          (hC k)
  have htend :
      Tendsto
        (fun k : ℕ =>
          ‖RNotes.Upstream.finiteQPoch
            ((t * (q ^ 2) ^ n) * (-q)) (q ^ 2) k‖)
        atTop
        (𝓝 ‖qPochhammerInfinity
          ((t * (q ^ 2) ^ n) * (-q)) (q ^ 2)‖) :=
    tendsto_norm.comp
      (tendsto_finiteQPoch_atTop
        ((t * (q ^ 2) ^ n) * (-q)) (q ^ 2) hq2)
  have hlimit := le_of_tendsto htend (Eventually.of_forall hfinite)
  simpa [show (t * (q ^ 2) ^ n) * (-q) =
      (-t * q) * (q ^ 2) ^ n by ring] using hlimit

/-- The varying finite numerator has the uniform elementary bound `2^n`. -/
theorem finite_parameter_norm_le (t q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (ht : ‖t‖ ≤ 1) :
    ‖RNotes.Upstream.finiteQPoch t (q ^ 2) n‖ ≤ (2 : ℝ) ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hbound :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      1 (q ^ 2) t 1 hq2 (by norm_num) ht n
  convert hbound using 1 <;> (try rfl) <;> norm_num

/-- Dominated convergence carries the product-tail series to `t = -1`. -/
theorem tendsto_parameterSeries_boundary (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto (fun N : ℕ => parameterSeries (boundaryParameter N) q)
      atTop (𝓝 (parameterSeries (-1) q)) := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
      (eulerPochhammerInfinity_ne_zero q hq)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_parameterProduct_norm_bound q hq
  have hbound : Summable (fun n : ℕ =>
      (C₁ * C₂) *
        ((2 : ℝ) ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular 2 q (by norm_num) hq).mul_left
      (C₁ * C₂)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖parameterTerm (boundaryParameter N) q n‖ ≤
          (C₁ * C₂) *
            ((2 : ℝ) ^ n * ‖q ^ RNotesQseries.triangular n‖) := by
    apply Eventually.of_forall
    intro N n
    rw [parameterTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch (boundaryParameter N) (q ^ 2) n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
            ‖qPochhammerInfinity
              (-boundaryParameter N * q * (q ^ 2) ^ n) (q ^ 2)‖ ≤
          (2 : ℝ) ^ n *
              ‖q ^ RNotesQseries.triangular n‖ * C₁ * C₂ := by
        gcongr
        · exact finite_parameter_norm_le
            (boundaryParameter N) q n hq (boundaryParameter_norm_le_one N)
        · exact hC₁ n
        · simpa [mul_assoc] using
            hC₂ (boundaryParameter N) n (boundaryParameter_norm_le_one N)
      _ = (C₁ * C₂) *
          ((2 : ℝ) ^ n * ‖q ^ RNotesQseries.triangular n‖) := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_parameterTerm_boundary q hq hq0) hdominated
  simpa [parameterSeries] using ht

/-- The product side of the local identity has the same radial limit. -/
theorem tendsto_parameterProduct_boundary (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (-q) q *
          qPochhammerInfinity (boundaryParameter N * q ^ 2) (q ^ 4))
      atTop
      (𝓝
        (qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q ^ 2) (q ^ 4))) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    have hq2norm := Heine.norm_sq_lt_one q hq
    simpa [show q ^ 4 = (q ^ 2) ^ 2 by ring] using
      Heine.norm_sq_lt_one (q ^ 2) hq2norm
  have hq40 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hp := tendsto_qPochhammerInfinity_parameter
    (Q := q ^ 4) (c := q ^ 2) hq4 hq40 tendsto_boundaryParameter
  have hp' :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (boundaryParameter N * q ^ 2) (q ^ 4))
        atTop (𝓝 (qPochhammerInfinity (-q ^ 2) (q ^ 4))) := by
    convert hp using 1 <;> (try rfl)
    · funext N
      congr 1
      ring
    · congr 1
      ring
  exact tendsto_const_nhds.mul hp'

/-- The denominator-free boundary identity produced by the Abel limit. -/
theorem boundaryParameterIdentity (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    parameterSeries (-1) q =
      qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-q ^ 2) (q ^ 4) := by
  have heq : ∀ N : ℕ,
      parameterSeries (boundaryParameter N) q =
        qPochhammerInfinity (-q) q *
          qPochhammerInfinity (boundaryParameter N * q ^ 2) (q ^ 4) :=
    fun N => localParameterIdentity (boundaryParameter N) q hq
      (boundaryParameter_norm_lt_one N)
  exact tendsto_nhds_unique
    ((tendsto_parameterSeries_boundary q hq hq0).congr'
      (Eventually.of_forall heq))
    (tendsto_parameterProduct_boundary q hq hq0)

/-! ## Specialization to the printed series -/

/-- Multiplication by `(q;q^2)_infinity` cancels the printed finite
denominator and produces the `t = -1` product-tail term. -/
theorem product_mul_leftTerm_eq_parameterTerm (q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftTerm q n =
      parameterTerm (-1) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hodd := Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 n
  rw [hsplit]
  unfold leftTerm parameterTerm
  field_simp [hEuler, hodd]

theorem product_mul_leftSeries_eq_parameterSeries (q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q =
      parameterSeries (-1) q := by
  rw [leftSeries, parameterSeries, ← tsum_mul_left]
  exact tsum_congr fun n => product_mul_leftTerm_eq_parameterTerm q n hq

/-- Positive-index source summands vanish at the zero base. -/
theorem leftTerm_q_zero_succ (n : ℕ) : leftTerm 0 (n + 1) = 0 := by
  have htri : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [leftTerm, htri]

@[simp] theorem leftSeries_q_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ n

/-- The Abel limit gives the product form of Entry 1.7.4. -/
theorem productIdentity (q : ℂ) (hq : chapterDomain q) :
    productStatement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [productStatement, qPochhammerInfinity, qPochhammerFactor]
  · rw [productStatement,
      product_mul_leftSeries_eq_parameterSeries q hq]
    exact boundaryParameterIdentity q hq hq0

/-! ## Product simplification to the theta quotient -/

/-- The remaining products are exactly the cross-multiplied theta quotient. -/
theorem theta_product_bridge (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) *
          qPochhammerInfinity q q =
      qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hsplitQ := qPochhammerInfinity_even_odd q q hq
  have hsplitQ' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplitQ
  have hsplitNeg := qPochhammerInfinity_even_odd (-q ^ 2) (q ^ 2) hq2
  have hsplitNeg' :
      qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) := by
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hsplitNeg
    convert hsplitNeg using 1 <;> (try rfl) <;> ring
  have hpair := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  have hpair' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hpair
  calc
    qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 4) (q ^ 4) *
          qPochhammerInfinity q q =
        qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2)) := by
      rw [← hsplitNeg', hsplitQ']
    _ = qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
    _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by rw [hpair']

/-- The row/column identity and the two controlled radial limits record the
source proof, with its implicit Abel boundary argument made explicit. -/
theorem relationToHeineAbelLimit (q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∀ N : ℕ,
      parameterSeries (boundaryParameter N) q =
        qPochhammerInfinity (-q) q *
          qPochhammerInfinity (boundaryParameter N * q ^ 2) (q ^ 4)) ∧
      Tendsto (fun N : ℕ => parameterSeries (boundaryParameter N) q)
        atTop (𝓝 (parameterSeries (-1) q)) ∧
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-q) q *
            qPochhammerInfinity (boundaryParameter N * q ^ 2) (q ^ 4))
        atTop
        (𝓝
          (qPochhammerInfinity (-q) q *
            qPochhammerInfinity (-q ^ 2) (q ^ 4))) :=
  ⟨fun N => localParameterIdentity (boundaryParameter N) q hq
      (boundaryParameter_norm_lt_one N),
    tendsto_parameterSeries_boundary q hq hq0,
    tendsto_parameterProduct_boundary q hq hq0⟩

/-- Entry 1.7.4 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    simpa [show q ^ 4 = (q ^ 2) ^ 2 by ring] using
      Heine.norm_sq_lt_one (q ^ 2) hq2
  have hA : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hC : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hD : qPochhammerInfinity (-q ^ 4) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 4) (q ^ 4) (by simpa [norm_pow] using hq4) hq4
  have hE : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hcross := productIdentity q hq
  rw [productStatement] at hcross
  have hbridge := theta_product_bridge q hq
  have hphi := Entry_1_4_9.phiNeg_eq_product_quotient q hq
  have hphi4 := Entry_1_4_9.phiNeg_eq_product_quotient (q ^ 4) hq4
  rw [statement, hphi, hphi4]
  calc
    leftSeries q =
        qPochhammerInfinity (-q) q *
            qPochhammerInfinity (-q ^ 2) (q ^ 4) /
          qPochhammerInfinity q (q ^ 2) := by
      apply (eq_div_iff hC).2
      simpa [mul_comm] using hcross
    _ =
        (qPochhammerInfinity (q ^ 4) (q ^ 4) /
            qPochhammerInfinity (-q ^ 4) (q ^ 4)) /
          (qPochhammerInfinity q q /
            qPochhammerInfinity (-q) q) := by
      field_simp [hA, hC, hD, hE]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hbridge

end RNotes.PartII.Chapter01.Entry_1_7_4


