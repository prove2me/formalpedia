-- Prove2me | Definitions.hex_96.hex_fa.Def_RNotes_PartII_Chapter03_Entry_3_4_1_SpecialValue
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_SpecialValue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:56:08.232208+00:00
-- url     : https://prove2.me/theorems/96fa6d5f-0aa3-5291-8d2d-b1f6fd1504dd
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_SpecialValue
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_SpecialValue` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_SpecialValue of the rnote repository at 10f18208.

import Definitions.hex_db.hex_aa.Def_RNotes_PartII_Chapter03_Entry_3_4_1_RadiusCapstone

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: the removable value `a=1`

The terminating Watson route used for the generic statement excludes
`a=1`: after centering the finite products, reflection needs the initial
factor `1-a`.  This is a restriction of that proof route, not a pole in
Ramanujan's printed identity.  We remove it by approaching `1` through the
annulus `|q| < |a| < 1`.  On this annulus every finite and infinite product
used by the generic theorem is nonzero for elementary norm reasons.

The first layer below packages those norm arguments explicitly.  Keeping the
two admissibility records derived rather than assumed prevents the later
continuity argument from hiding an infinite family of regularity hypotheses.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open Filter
open scoped Topology

/-! ## Product regularity on the inner annulus -/

/-- If `|q| < |a| < 1`, then both denominator families appearing in the two
unilateral series, their infinite limits, and the theta denominator are
nonzero.  The theta factor is handled through Jacobi's product formula; its
three factors have parameters `-a`, `-q²/a`, and `q²`, all in the open unit
disk for base `q²`. -/
theorem denominatorAdmissible_of_norm_between
    {a q : ℂ} (hq0 : q ≠ 0) (hqa : ‖q‖ < ‖a‖) (ha : ‖a‖ < 1) :
    DenominatorAdmissible a q := by
  have hq : ‖q‖ < 1 := hqa.trans ha
  have ha0 : a ≠ 0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    calc
      ‖a‖ * ‖q‖ < 1 * 1 :=
        mul_lt_mul ha hq.le (norm_pos_iff.mpr hq0) (by norm_num)
      _ = 1 := by ring
  have hqaDiv : ‖q / a‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hqa
  have hq2a : ‖q ^ 2 / a‖ < 1 := by
    rw [norm_div, norm_pow]
    have hq_sq_lt_a : ‖q‖ ^ 2 < ‖a‖ := by
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hsquare : ‖q‖ ^ 2 < ‖q‖ := by
        nlinarith [mul_pos hqpos (sub_pos.mpr hq)]
      exact hsquare.trans hqa
    exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hq_sq_lt_a
  have hb0 : q ^ 2 / a ≠ 0 := div_ne_zero (pow_ne_zero 2 hq0) ha0
  have hbase : a * (q ^ 2 / a) = q ^ 2 := by
    field_simp [ha0]
  have htheta : ramanujanTheta a (q ^ 2 / a) ≠ 0 := by
    have hthetaEq := ramanujanTheta_eq_thetaProduct
      a (q ^ 2 / a) ha0 hb0 (by simpa [hbase] using hq2)
    rw [hthetaEq]
    unfold ramanujanThetaProduct
    rw [hbase]
    exact mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-a) (q ^ 2) (by simpa using ha) hq2)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-(q ^ 2 / a)) (q ^ 2) (by simpa using hq2a) hq2))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  exact ⟨
    fun n => finiteQPoch_ne_zero_of_norm_lt_one (a * q) q haq hq (2 * n),
    fun n => finiteQPoch_ne_zero_of_norm_lt_one (-q / a) (q ^ 2)
      (by simpa using hqaDiv) hq2 n,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (a * q) q haq hq,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q / a) (q ^ 2)
      (by simpa using hqaDiv) hq2,
    htheta⟩

/-- The same annulus makes every product canceled in Bailey's product
normalization nonzero.  Writing all nine fields out is intentional: it
exhibits the exact analytic content of the auxiliary admissibility record,
including the telescoping factor `1+a`. -/
theorem baileyProductAdmissible_of_norm_between
    {a q : ℂ} (hqa : ‖q‖ < ‖a‖) (ha : ‖a‖ < 1) :
    BaileyProductAdmissible a q := by
  have hq : ‖q‖ < 1 := hqa.trans ha
  have ha0 : a ≠ 0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqaDiv : ‖q / a‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hqa
  have hq2a : ‖q ^ 2 / a‖ < 1 := by
    rw [norm_div, norm_pow]
    have hq_sq_lt_a : ‖q‖ ^ 2 < ‖a‖ := by
      nlinarith [norm_nonneg q,
        mul_pos (sub_pos.mpr hq) (norm_pos_iff.mpr
          (norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))))]
    exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hq_sq_lt_a
  have haq : ‖a * q‖ < 1 := by
    rw [norm_mul]
    by_cases hq0 : q = 0
    · simp [hq0]
    · calc
        ‖a‖ * ‖q‖ < 1 * 1 :=
          mul_lt_mul ha hq.le (norm_pos_iff.mpr hq0) (by norm_num)
        _ = 1 := by ring
  have ha2q2 : ‖a ^ 2 * q ^ 2‖ < 1 := by
    rw [← mul_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (a * q)) haq (by norm_num)
  have hq2a2 : ‖q ^ 2 / a ^ 2‖ < 1 := by
    rw [← div_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q / a)) hqaDiv (by norm_num)
  have honea : 1 + a ≠ 0 := by
    intro hzero
    have hneg : a = -1 := by linear_combination hzero
    rw [hneg] at ha
    norm_num at ha
  exact ⟨
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q / a) (q ^ 2) hqaDiv hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2 / a) (q ^ 2) hq2a hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-a * q) (q ^ 2)
      (by simpa only [norm_mul, norm_neg] using haq) hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (a ^ 2 * q ^ 2) (q ^ 2)
      ha2q2 hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2 / a ^ 2) (q ^ 2)
      hq2a2 hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2,
    honea,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-a) (q ^ 2)
      (by simpa using ha) hq2,
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q ^ 2 / a) (q ^ 2)
      (by simpa only [norm_div, norm_neg, norm_pow] using hq2a) hq2⟩

/-! ## Continuity of the fixed-radius identity in `a` -/

/-- A finite q-Pochhammer is a polynomial in its first parameter.  This
local continuity API is used below with parameters involving `a`, `a⁻¹`,
and `a²`; the only reciprocal singularity is therefore the visible point
`a=0`, far from the endpoint `a=1`. -/
@[fun_prop]
private theorem continuous_finiteQPoch_parameter_a (Q : ℂ) (n : ℕ) :
    Continuous (fun z : ℂ => Upstream.finiteQPoch z Q n) := by
  induction n with
  | zero => simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      simp only [Upstream.finiteQPoch_succ]
      fun_prop

/-- Composition form of finite-product continuity, registered for the
property tactic used in the fixed-radius rational expressions. -/
@[fun_prop]
private theorem continuousAt_finiteQPoch_comp_a
    {f : ℂ → ℂ} {z Q : ℂ} {n : ℕ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => Upstream.finiteQPoch (f x) Q n) z := by
  first | exact (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf
        | (have hsimpa_aux := (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf; simp only [Function.comp_apply, ContinuousAt] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf; simp only [Function.comp_apply, ContinuousAt] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta Function.comp_apply; simpa only [Function.comp_apply, ContinuousAt] using (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf)
        | (delta ContinuousAt; simpa only [Function.comp_apply, ContinuousAt] using (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf)
        | simpa only [Function.comp_apply, ContinuousAt] using (continuous_finiteQPoch_parameter_a Q n).continuousAt.comp hf

/-- The homogeneous inverse-parameter block is polynomial in its second
argument. -/
@[fun_prop]
private theorem continuous_inverseParameterDeformation_a (Q : ℂ) (n : ℕ) :
    Continuous (fun z : ℂ =>
      Chapter02.LimitingSearsThomae.inverseParameterDeformation Q z n) := by
  unfold Chapter02.LimitingSearsThomae.inverseParameterDeformation
  fun_prop

/-- Composition form of polynomial continuity for the homogeneous block. -/
@[fun_prop]
private theorem continuousAt_inverseParameterDeformation_comp_a
    {f : ℂ → ℂ} {z Q : ℂ} {n : ℕ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x =>
      Chapter02.LimitingSearsThomae.inverseParameterDeformation Q (f x) n) z := by
  first | exact (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf
        | (have hsimpa_aux := (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf; simp only [Function.comp_apply, ContinuousAt] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf; simp only [Function.comp_apply, ContinuousAt] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta Function.comp_apply; simpa only [Function.comp_apply, ContinuousAt] using (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf)
        | (delta ContinuousAt; simpa only [Function.comp_apply, ContinuousAt] using (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf)
        | simpa only [Function.comp_apply, ContinuousAt] using (continuous_inverseParameterDeformation_a Q n).continuousAt.comp hf

/-- The value at homogeneous parameter zero is a signed triangular power of
the base, hence is nonzero for nonzero base. -/
private theorem inverseParameterDeformation_zero_ne_zero_a
    (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    Chapter02.LimitingSearsThomae.inverseParameterDeformation Q 0 n ≠ 0 := by
  rw [Chapter02.LimitingSearsThomae.inverseParameterDeformation_at_zero]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero _ hQ)

/-- A nonzero convergent infinite product has no zero finite prefix. -/
private theorem finiteQPoch_ne_zero_of_infinity_ne_zero_a
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch x Q n ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift x Q hQ n
  intro hzero
  apply hinfinity
  rw [hsplit, hzero, zero_mul]

/-- Finite sums preserve pointwise continuity. -/
@[fun_prop]
private theorem continuousAt_finset_sum_a
    {s : Finset ℕ} {f : ℕ → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) z := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const :
      ContinuousAt (fun _ : ℂ => (0 : ℂ)) z)
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- At fixed radius, the normalized left block is continuous in Bailey's
parameter at `a=1`.  Every division denominator is nonzero there by the
finite endpoint record; unlike the later infinite-series passage, this is a
purely finite rational-function fact. -/
private theorem continuousAt_finiteLeftDeformationSum_a_one
    (q : ℂ) (N : ℕ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible 1 q) :
    ContinuousAt (fun a : ℂ => finiteLeftDeformationSum a q 0 N) 1 := by
  have hpositive : ∀ n,
      Upstream.finiteQPoch ((1 : ℂ) * q) q (2 * n) ≠ 0 := by
    intro n
    exact hden.1 n
  have hnegative : ∀ m,
      Upstream.finiteQPoch (-q / (1 : ℂ)) (q ^ 2) m ≠ 0 := by
    intro m
    exact hden.2.1 m
  have hnegativeDen : ∀ m,
      Upstream.finiteQPoch 0 (q ^ 2) m *
        Upstream.finiteQPoch (-q / (1 : ℂ)) (q ^ 2) m ≠ 0 := by
    intro m
    exact mul_ne_zero (by simp [Upstream.finiteQPoch]) (hnegative m)
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hshift : ‖(q ^ 2) ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by omega)
  have hcorrection : ∀ n,
      Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
        Chapter02.LimitingSearsThomae.inverseParameterDeformation (q ^ 2) 0 n ≠ 0 := by
    intro n
    exact mul_ne_zero
      (finiteQPoch_ne_zero_of_norm_lt_one
        ((q ^ 2) ^ (N + 1)) (q ^ 2) hshift hQ n)
      (inverseParameterDeformation_zero_ne_zero_a (q ^ 2) hQ0 n)
  unfold finiteLeftDeformationSum leftDeformationTerm
    leftNegativeDeformationTerm cauchyLeftPositiveCorrection
    cauchyLeftNegativeCorrection
  simp only [mul_zero, zero_mul, zero_div]
  fun_prop (disch := first
    | (with_reducible exact hnegativeDen _)
    | (with_reducible exact hpositive _)
    | (with_reducible exact hcorrection _)
    | simp_all [Upstream.finiteQPoch]
    | exact hnegativeDen _
    | exact hpositive _
    | exact hcorrection _)

set_option maxHeartbeats 500000

/-- The fixed-radius right block is continuous in `a` at `1`.  Its moving
parameters are polynomial or reciprocal-polynomial expressions, while all
finite q-Pochhammer denominators are supplied by endpoint regularity. -/
private theorem continuousAt_finiteRightDeformationSum_a_one
    (q : ℂ) (N : ℕ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hbailey : BaileyProductAdmissible 1 q) :
    ContinuousAt (fun a : ℂ => finiteRightDeformationSum a q 0 N) 1 := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hminusOneInfinity : qPochhammerInfinity (-1) (q ^ 2) ≠ 0 := by
    simpa using hbailey.2.2.2.2.2.2.2.1
  have hpositive : ∀ n,
      Upstream.finiteQPoch (-(1 : ℂ)) (q ^ 2) n ≠ 0 := by
    intro n
    exact finiteQPoch_ne_zero_of_infinity_ne_zero_a
      (-1) (q ^ 2) hQ hminusOneInfinity n
  have hnegative : ∀ m,
      Upstream.finiteQPoch (-1 / (1 : ℂ)) (q ^ 2) m ≠ 0 := by
    intro m
    simpa using finiteQPoch_ne_zero_of_infinity_ne_zero_a
      (-1) (q ^ 2) hQ hminusOneInfinity m
  have hpositiveDen : ∀ n,
      Upstream.finiteQPoch (-(1 : ℂ)) (q ^ 2) n *
        Upstream.finiteQPoch 0 (q ^ 2) n ≠ 0 := by
    intro n
    exact mul_ne_zero (hpositive n) (by simp [Upstream.finiteQPoch])
  have hnegativeDen : ∀ m,
      Upstream.finiteQPoch (-1 / (1 : ℂ)) (q ^ 2) m *
        Upstream.finiteQPoch 0 (q ^ 2) m ≠ 0 := by
    intro m
    exact mul_ne_zero (hnegative m) (by simp [Upstream.finiteQPoch])
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hshift : ‖(q ^ 2) ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by omega)
  have hshiftFinite : ∀ n,
      Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n ≠ 0 := by
    intro n
    exact finiteQPoch_ne_zero_of_norm_lt_one
      ((q ^ 2) ^ (N + 1)) (q ^ 2) hshift hQ n
  have hcorrection : ∀ n,
      (q ^ 2) ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
        Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n ≠ 0 := by
    intro n
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0)
      (hshiftFinite n)) (hshiftFinite n)
  have hcorrectionDiv : ∀ n,
      (q ^ 2) ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
        Upstream.finiteQPoch
          ((q ^ 2) ^ (N + 1) / (1 : ℂ) ^ 2) (q ^ 2) n ≠ 0 := by
    intro n
    simpa using hcorrection n
  unfold finiteRightDeformationSum rightDeformationTerm
    rightNegativeDeformationTerm cauchyRightPositiveCorrection
    cauchyRightNegativeCorrection
  simp only [mul_zero]
  fun_prop (disch := first
    | (with_reducible exact hpositiveDen _)
    | (with_reducible exact hnegativeDen _)
    | (with_reducible exact hcorrectionDiv _)
    | (with_reducible exact hcorrection _)
    | simp_all [Upstream.finiteQPoch]
    | exact hpositiveDen _
    | exact hnegativeDen _
    | exact hcorrectionDiv _
    | exact hcorrection _)

set_option maxHeartbeats 200000

/-- The finite Bailey prefactor is continuous in `a` at `1`; all four
denominator products are nonzero by the endpoint record. -/
private theorem continuousAt_finiteBaileyPrefactorCore_a_one
    (q : ℂ) (N : ℕ) (hendpoint : FiniteHomogeneousEndpointRegular 1 q N) :
    ContinuousAt (fun a : ℂ => finiteBaileyPrefactorCore a q 0 N) 1 := by
  have hprefactor :
      Upstream.finiteQPoch ((1 : ℂ) ^ 2 * (q ^ 2)) (q ^ 2) N *
        Upstream.finiteQPoch ((q ^ 2) / ((1 : ℂ) ^ 2)) (q ^ 2) N *
        Upstream.finiteQPoch q (q ^ 2) N ≠ 0 :=
    hendpoint.prefactorDen
  unfold finiteBaileyPrefactorCore
  simp only [mul_zero]
  fun_prop (disch := simp_all [Upstream.finiteQPoch])

/-! ## A regular radial sequence approaching `a=1` -/

/-- A real sequence contained in `|q|<|a|<1`.  Its first member is the
midpoint between `|q|` and `1`; later members approach `1` geometrically.
The shift `N+1` keeps every member strictly below the endpoint. -/
noncomputable def specialParameter (q : ℂ) (N : ℕ) : ℂ :=
  (((1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) : ℝ)) : ℂ)

/-- The radial sequence converges to `1`. -/
theorem tendsto_specialParameter (q : ℂ) :
    Tendsto (specialParameter q) atTop (nhds 1) := by
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N + 1))
      atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hreal : Tendsto
      (fun N : ℕ => 1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
  change Tendsto
    (fun N : ℕ => (((1 - ((1 - ‖q‖) / 2) *
      (1 / 2 : ℝ) ^ (N + 1) : ℝ)) : ℂ)) atTop (nhds 1)
  first | exact (Complex.continuous_ofReal.tendsto 1).comp hreal
        | (have hsimpa_aux := (Complex.continuous_ofReal.tendsto 1).comp hreal; simp only [Function.comp_apply, Complex.ofReal_one] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (Complex.continuous_ofReal.tendsto 1).comp hreal; simp only [Function.comp_apply, Complex.ofReal_one] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta Function.comp_apply; simpa only [Function.comp_apply, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hreal)
        | (delta Complex.ofReal_one; simpa only [Function.comp_apply, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hreal)
        | simpa only [Function.comp_apply, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hreal

/-- Every radial parameter lies strictly outside the inner circle `|a|=|q|`
when `|q|<1`. -/
theorem norm_lt_specialParameter {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ‖q‖ < ‖specialParameter q N‖ := by
  have hp1 : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have hle : (1 / 2 : ℝ) ^ N ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hdelta : 0 < (1 - ‖q‖) / 2 := by linarith
  have hreal : ‖q‖ <
      1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hp1 hdelta.le]
  rw [specialParameter, Complex.norm_real, Real.norm_of_nonneg]
  · exact hreal
  · exact le_trans (norm_nonneg q) hreal.le

/-- Every radial parameter stays strictly below the unit circle. -/
theorem specialParameter_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    ‖specialParameter q N‖ < 1 := by
  have hp : 0 < (1 / 2 : ℝ) ^ (N + 1) := by positivity
  have hp_le : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hdelta : 0 < (1 - ‖q‖) / 2 := by linarith
  have hdelta_le : (1 - ‖q‖) / 2 ≤ 1 / 2 := by
    nlinarith [norm_nonneg q]
  have hnonneg : 0 ≤
      1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) := by
    nlinarith [mul_le_mul hdelta_le hp_le (by positivity) (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  rw [specialParameter, Complex.norm_real, Real.norm_of_nonneg]
  · nlinarith [mul_pos hdelta hp]
  · exact hnonneg

/-- No radial member equals the endpoint. -/
theorem specialParameter_ne_one {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    specialParameter q N ≠ 1 := by
  intro hone
  have := congrArg norm hone
  exact (ne_of_lt (specialParameter_norm_lt_one hq N)) (by simpa using this)

/-- The radial members satisfy the corrected source domain. -/
theorem specialParameter_sourceDomain {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    sourceDomain (specialParameter q N) q := by
  refine ⟨hq, ?_⟩
  exact norm_ne_zero_iff.mp
    (ne_of_gt ((norm_nonneg q).trans_lt (norm_lt_specialParameter hq N)))

/-! ## Removal of the finite-Watson route condition -/

/-- The fixed-radius normalized Watson identity also holds at `a=1`.
Apply the generic theorem to the regular radial sequence, then use the three
finite rational-function continuity lemmas and uniqueness of limits.  No
continuity or uniform convergence of an infinite series is used here. -/
theorem finiteWatsonDeformationNormalized_zero_one
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible 1 q)
    (hbailey : BaileyProductAdmissible 1 q) (N : ℕ) :
    finiteBaileyPrefactorCore 1 q 0 N *
        finiteRightDeformationSum 1 q 0 N =
      finiteLeftDeformationSum 1 q 0 N := by
  have hparameter := tendsto_specialParameter q
  have hfinite : ∀ M : ℕ,
      finiteBaileyPrefactorCore (specialParameter q M) q 0 N *
          finiteRightDeformationSum (specialParameter q M) q 0 N =
        finiteLeftDeformationSum (specialParameter q M) q 0 N := by
    intro M
    have hqa := norm_lt_specialParameter hq M
    have ha := specialParameter_norm_lt_one hq M
    exact finiteWatsonDeformationNormalized_zero_of_admissible
      (specialParameter_sourceDomain hq M) hq0
      (specialParameter_ne_one hq M)
      (denominatorAdmissible_of_norm_between hq0 hqa ha)
      (baileyProductAdmissible_of_norm_between hqa ha) N
  have hleft :=
    (continuousAt_finiteLeftDeformationSum_a_one q N hq hq0 hden).tendsto.comp
      hparameter
  have hright :=
    (continuousAt_finiteRightDeformationSum_a_one q N hq hq0 hbailey).tendsto.comp
      hparameter
  have hendpoint := finiteHomogeneousEndpointRegular_of_admissible
    (⟨hq, by norm_num⟩ : sourceDomain 1 q) hq0 hden hbailey N
  have hprefactor :=
    (continuousAt_finiteBaileyPrefactorCore_a_one q N hendpoint).tendsto.comp
      hparameter
  have hproductAsLeft : Tendsto
      (fun M : ℕ => finiteLeftDeformationSum (specialParameter q M) q 0 N)
      atTop
      (nhds (finiteBaileyPrefactorCore 1 q 0 N *
        finiteRightDeformationSum 1 q 0 N)) := by
    exact (hprefactor.mul hright).congr'
      (Eventually.of_forall fun M => hfinite M)
  exact tendsto_nhds_unique hproductAsLeft hleft

/-! ## The special and unrestricted capstones -/

/-- The Bailey-limit brick at the formerly excluded endpoint `a=1`.
The final radius passage is identical to the generic capstone; only its
fixed-radius identity is replaced by the radial-continuity theorem above. -/
theorem baileyLimitStatement_one
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible 1 q)
    (hbailey : BaileyProductAdmissible 1 q) :
    baileyLimitStatement 1 q := by
  have hsource : sourceDomain 1 q := ⟨hq, by norm_num⟩
  have hpref := tendsto_finiteBaileyPrefactorCore_zero hsource hbailey
  have hright := tendsto_finiteRightDeformationSum_zero
    hsource hq0 hden hbailey
  have hleft := tendsto_finiteLeftDeformationSum_zero hsource hq0 hden
  have hfinite : ∀ N : ℕ,
      finiteBaileyPrefactorCore 1 q 0 N *
          finiteRightDeformationSum 1 q 0 N =
        finiteLeftDeformationSum 1 q 0 N :=
    finiteWatsonDeformationNormalized_zero_one hq hq0 hden hbailey
  have hproductAsLeft : Tendsto
      (fun N : ℕ => finiteLeftDeformationSum 1 q 0 N)
      atTop
      (nhds (((1 + (1 : ℂ)) * baileyPrefactor 1 q) *
        (baileyThetaSeries 1 q / (1 + 1)))) := by
    exact (hpref.mul hright).congr'
      (Eventually.of_forall fun N => hfinite N)
  have hlimit :
      ((1 + (1 : ℂ)) * baileyPrefactor 1 q) *
          (baileyThetaSeries 1 q / (1 + 1)) =
        firstSeries 1 q + secondSeries 1 q :=
    tendsto_nhds_unique hproductAsLeft hleft
  unfold baileyLimitStatement
  calc
    firstSeries 1 q + secondSeries 1 q =
        ((1 + (1 : ℂ)) * baileyPrefactor 1 q) *
          (baileyThetaSeries 1 q / (1 + 1)) := hlimit.symm
    _ = baileyPrefactor 1 q * baileyThetaSeries 1 q := by ring

/-- Bailey's bilateral transformation at `a=1`. -/
theorem baileyTransformStatement_one
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible 1 q)
    (hbailey : BaileyProductAdmissible 1 q) :
    baileyTransformStatement 1 q := by
  unfold baileyTransformStatement
  rw [baileyBilateralSeries_eq_sourceSeries
    (⟨hq, by norm_num⟩ : sourceDomain 1 q) hq0 hden]
  exact baileyLimitStatement_one hq hq0 hden hbailey

/-- Ramanujan's printed Entry 3.4.1 at the removable endpoint `a=1`. -/
theorem statement_one
    {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible 1 q)
    (hbailey : BaileyProductAdmissible 1 q) :
    statement 1 q := by
  exact statement_of_baileyLimit
    (⟨hq, by norm_num⟩ : sourceDomain 1 q) hq0 hden hbailey
    (baileyLimitStatement_one hq hq0 hden hbailey)

/-- Entry 3.4.1 on its entire corrected regular locus.  The proof separates
the generic Watson path from its removable `a=1` endpoint internally, so no
route-specific exclusion remains in the public theorem. -/
theorem statement_of_finiteWatson_all
    {a q : ℂ} (hsource : sourceDomain a q) (hq0 : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) :
    statement a q := by
  by_cases ha1 : a = 1
  · subst a
    exact statement_one hsource.1 hq0 hden hbailey
  · exact statement_of_finiteWatson hsource hq0 ha1 hden hbailey

end RNotes.PartII.Chapter03.Entry_3_4_1


