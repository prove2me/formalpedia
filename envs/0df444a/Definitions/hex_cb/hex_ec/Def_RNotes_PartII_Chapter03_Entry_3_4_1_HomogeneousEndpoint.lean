-- Prove2me | Definitions.hex_cb.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_4_1_HomogeneousEndpoint
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_HomogeneousEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:49:57.960754+00:00
-- url     : https://prove2.me/theorems/cbec5d47-18e4-53bf-b81a-b23097c4a25d
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_HomogeneousEndpoint
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_HomogeneousEndpoint` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_HomogeneousEndpoint of the rnote repository at 10f18208.

import Definitions.hex_73.hex_c1.Def_RNotes_PartII_Chapter03_Entry_3_4_1_FinitePrefactor

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: the homogeneous finite-radius endpoint

The terminating Watson specialization is stated only for a nonzero auxiliary
parameter `t`, because its conventional coordinates contain `1/t`.  The
deformation cores constructed for Entry 3.4.1 are instead homogeneous in
`t` and remain meaningful at `t=0`.  This module supplies the topological
bridge between those two presentations.

There are two logically separate inputs.  First, the displayed homogeneous
finite sums and prefactor are continuous at `t=0`; their endpoint
denominators follow from the source and Bailey product admissibility
conditions.  Second, one must exhibit any sequence of regular nonzero Watson
parameters converging to zero.  The final theorem below isolates that
finite-exception problem without assuming regularity at the endpoint itself.
-/

open Filter Topology

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open RNotes.Foundation.FiniteWatson
open Chapter02.LimitingSearsThomae

/-! ## Polynomial continuity and endpoint nonvanishing -/

/-- At fixed base and length, the reciprocal-parameter deformation is a
polynomial in the homogeneous parameter.  This is the elementary continuity
fact that replaces any appeal to the singular expression `(1/t;Q)_n t^n`. -/
private theorem continuous_inverseParameterDeformation_parameter
    (Q : ℂ) (n : ℕ) :
    Continuous (fun t : ℂ => inverseParameterDeformation Q t n) := by
  unfold inverseParameterDeformation
  fun_prop

/-- A finite q-Pochhammer symbol is a polynomial in its first parameter.
The induction is deliberately kept at the finite-product level, so no
analytic infinite-product theorem enters the endpoint passage. -/
private theorem continuous_finiteQPoch_parameter (Q : ℂ) (n : ℕ) :
    Continuous (fun t : ℂ => Upstream.finiteQPoch t Q n) := by
  induction n with
  | zero =>
      simpa using (continuous_const : Continuous (fun _ : ℂ => (1 : ℂ)))
  | succ n ih =>
      simp only [Upstream.finiteQPoch_succ]
      fun_prop

/-- The nonnegative left deformation core is continuous at the homogeneous
endpoint.  Its denominator is independent of `t`, so this assertion remains
true even on a singular source locus under Lean's totalized division. -/
private theorem continuousAt_leftDeformationTerm
    (a q : ℂ) (n : ℕ) :
    ContinuousAt (fun t : ℂ => leftDeformationTerm a q t n) 0 := by
  unfold leftDeformationTerm
  exact ((((continuous_const.mul
    (continuous_inverseParameterDeformation_parameter (q ^ 2) n)).mul
      continuous_const).div_const _).continuousAt)

/-- The negative left core is continuous at zero once its source denominator
`(-q/a;q²)_m` is nonzero.  The remaining moving denominator tends to
`(0;q²)_m=1`. -/
private theorem continuousAt_leftNegativeDeformationTerm
    (a q : ℂ) (m : ℕ)
    (hden : Upstream.finiteQPoch (-q / a) (q ^ 2) m ≠ 0) :
    ContinuousAt (fun t : ℂ => leftNegativeDeformationTerm a q t m) 0 := by
  unfold leftNegativeDeformationTerm
  apply ContinuousAt.mul
  · apply ContinuousAt.div
    · exact continuous_const.continuousAt
    · exact ((continuous_finiteQPoch_parameter (q ^ 2) m).comp
          (continuous_const.mul continuous_id)).mul continuous_const |>.continuousAt
    · simpa using hden
  · fun_prop

/-- When the base is nonzero, the polynomial deformation has no zero at its
homogeneous endpoint: its value is a sign times a triangular power of the
base.  This supplies the moving denominator in the positive Cauchy
correction. -/
private theorem inverseParameterDeformation_zero_ne_zero
    (Q : ℂ) (hQ : Q ≠ 0) (n : ℕ) :
    inverseParameterDeformation Q 0 n ≠ 0 := by
  rw [inverseParameterDeformation_at_zero]
  exact mul_ne_zero (pow_ne_zero n (by norm_num))
    (pow_ne_zero _ hQ)

/-- Exact finite denominator data needed only for continuity of the
homogeneous normalized identity at a fixed radius `N`.  These conditions are
strictly endpoint conditions: they neither mention the reciprocal Watson
parameter nor assume the target equality. -/
structure FiniteHomogeneousEndpointRegular
    (a q : ℂ) (N : ℕ) : Prop where
  q_ne_zero : q ≠ 0
  leftPositiveCoreDen : ∀ n ≤ N,
    Upstream.finiteQPoch (a * q) q (2 * n) ≠ 0
  leftNegativeCoreDen : ∀ m, 1 ≤ m → m ≤ N →
    Upstream.finiteQPoch (-q / a) (q ^ 2) m ≠ 0
  rightPositiveCoreDen : ∀ n ≤ N,
    Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0
  rightNegativeCoreDen : ∀ m, 1 ≤ m → m ≤ N →
    Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0
  leftPositiveCorrectionDen : ∀ n ≤ N,
    Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n ≠ 0
  prefactorDen :
    Upstream.finiteQPoch (a ^ 2 * (q ^ 2)) (q ^ 2) N *
      Upstream.finiteQPoch ((q ^ 2) / (a ^ 2)) (q ^ 2) N *
      Upstream.finiteQPoch q (q ^ 2) N ≠ 0

/-- A nonzero convergent infinite q-Pochhammer product has every finite
prefix nonzero.  The proof uses the exact prefix-times-tail factorization;
no converse infinite-product theorem or cancellation is required. -/
private theorem finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch x Q n ≠ 0 := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift x Q hQ n
  intro hzero
  apply hinfinity
  rw [hsplit, hzero, zero_mul]

/-- A nonzero infinite product excludes each of its individual linear
factors.  We pass through the prefix of length `j+1`, keeping this elementary
fact independent of any converse theorem about infinite products. -/
private theorem qPochhammerFactor_ne_zero_of_infinity_ne_zero
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (j : ℕ) :
    1 - x * Q ^ j ≠ 0 := by
  exact finiteQPoch_factor_ne_zero_of_lt x Q (M := j + 1) (by omega)
    (finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
      x Q hQ hinfinity (j + 1))

/-- Two-sided infinite-product admissibility controls every finite product
centered at an arbitrary radius.  Factors on or beyond the center belong to
the forward family `(x;Q)_∞`; factors before the center are inverted and
belong to `(Q/x;Q)_∞`.  This factorwise split is the finite elementary
mechanism behind the Cauchy-centered Watson regularity conditions. -/
theorem finiteQPoch_centered_ne_zero
    (x Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hforward : qPochhammerInfinity x Q ≠ 0)
    (hbackward : qPochhammerInfinity (Q / x) Q ≠ 0)
    (R K : ℕ) :
    Upstream.finiteQPoch (x * Q⁻¹ ^ R) Q K ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  by_cases hj : R ≤ j
  · let d := j - R
    have hj_eq : j = R + d := by omega
    have hf := qPochhammerFactor_ne_zero_of_infinity_ne_zero
      x Q hQ hforward d
    rw [hj_eq]
    have hcancel : Q⁻¹ ^ R * Q ^ R = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero R hQ0)]
    have hparameter : x * Q⁻¹ ^ R * Q ^ (R + d) = x * Q ^ d := by
      rw [pow_add]
      calc
        x * Q⁻¹ ^ R * (Q ^ R * Q ^ d) =
            x * (Q⁻¹ ^ R * Q ^ R) * Q ^ d := by ring
        _ = x * Q ^ d := by rw [hcancel, mul_one]
    rw [hparameter]
    exact hf
  · let d := R - j - 1
    have hR_eq : R = j + 1 + d := by omega
    have hf := qPochhammerFactor_ne_zero_of_infinity_ne_zero
      (Q / x) Q hQ hbackward d
    intro hzero
    apply hf
    have hcancel : Q⁻¹ ^ j * Q ^ j = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero j hQ0)]
    have hparameter : x * Q⁻¹ ^ R * Q ^ j = x * Q⁻¹ ^ (d + 1) := by
      rw [hR_eq, show j + 1 + d = j + (d + 1) by omega, pow_add]
      calc
        x * (Q⁻¹ ^ j * Q⁻¹ ^ (d + 1)) * Q ^ j =
            x * (Q⁻¹ ^ j * Q ^ j) * Q⁻¹ ^ (d + 1) := by ring
        _ = x * Q⁻¹ ^ (d + 1) := by rw [hcancel, mul_one]
    rw [hparameter, sub_eq_zero] at hzero
    rw [sub_eq_zero]
    have hpow : Q ^ (d + 1) ≠ 0 := pow_ne_zero _ hQ0
    have hxpow : x = Q ^ (d + 1) := by
      have hzero' : 1 = x * (Q ^ (d + 1))⁻¹ := by
        simpa [inv_pow] using hzero
      have := congrArg (fun z : ℂ => z * Q ^ (d + 1)) hzero'
      simpa [hpow, mul_assoc] using this.symm
    rw [hxpow, pow_succ]
    field_simp [hQ0]

/-- The source denominator conditions and Bailey's product regularity imply
all finite endpoint denominators used by the homogeneous continuity proof.
The only slightly shifted family is `(-1/a;q²)_m`: its initial factor is
controlled by `1+a≠0`, while the remaining prefix comes from
`(-q²/a;q²)_∞`. -/
theorem finiteHomogeneousEndpointRegular_of_admissible
    {a q : ℂ} (hsource : sourceDomain a q) (hq : q ≠ 0)
    (hden : DenominatorAdmissible a q)
    (hbailey : BaileyProductAdmissible a q) (N : ℕ) :
    FiniteHomogeneousEndpointRegular a q N := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hsource.1 (by norm_num)
  rcases hbailey with
    ⟨_hqa, _hQa, _hnegaq, hAQ, hQA, hqprod, h1pa, hnega, hnegQa⟩
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _hn
    exact hden.1 n
  · intro m _hm _hmN
    exact hden.2.1 m
  · intro n _hn
    exact finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
      (-a) (q ^ 2) hQ hnega n
  · intro m _hm _hmN
    have hshift : Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m ≠ 0 :=
      finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
        (-q ^ 2 / a) (q ^ 2) hQ hnegQa m
    have hone : 1 - (-1 / a) ≠ 0 := by
      intro hzero
      apply h1pa
      field_simp [hsource.2] at hzero ⊢
      linear_combination hzero
    have hparameter : (-1 / a) * (q ^ 2) = -q ^ 2 / a := by ring
    have hleft :
        (1 - (-1 / a)) *
            Upstream.finiteQPoch ((-1 / a) * (q ^ 2)) (q ^ 2) m ≠ 0 :=
      mul_ne_zero hone (by simpa [hparameter] using hshift)
    rw [finiteQPoch_parameter_shift] at hleft
    exact (mul_ne_zero_iff.mp hleft).2
  · intro n _hn
    apply finiteQPoch_ne_zero_of_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (q ^ 2)) hQ (by omega)
    · exact hQ
  · exact mul_ne_zero
      (mul_ne_zero
        (finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
          (a ^ 2 * q ^ 2) (q ^ 2) hQ hAQ N)
        (finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
          (q ^ 2 / a ^ 2) (q ^ 2) hQ hQA N))
      (finiteQPoch_ne_zero_of_qPochhammerInfinity_ne_zero
        q (q ^ 2) hQ hqprod N)

/-! ## Continuity of the four corrected finite blocks -/

/-- The positive left Cauchy correction is continuous at `t=0`.  Its moving
inverse deformation has a nonzero triangular-power endpoint, while the other
denominator prefix lies strictly inside the unit disk. -/
private theorem continuousAt_leftPositiveCorrection
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0)
    (hprefix : Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n ≠ 0) :
    ContinuousAt (fun t : ℂ => cauchyLeftPositiveCorrection a q t N n) 0 := by
  unfold cauchyLeftPositiveCorrection
  dsimp only
  apply ContinuousAt.div
  · exact continuous_const.continuousAt
  · exact (continuous_const.mul
      ((continuous_inverseParameterDeformation_parameter (q ^ 2) n).comp
        (((continuous_const.mul continuous_id).mul continuous_const).div_const _))).continuousAt
  · exact mul_ne_zero hprefix
      (by simpa using
        inverseParameterDeformation_zero_ne_zero (q ^ 2) (pow_ne_zero 2 hq) n)

/-- The negative left Cauchy correction is polynomial in `t` divided by a
constant.  Hence it is continuous at the endpoint without an additional
nonvanishing assumption. -/
private theorem continuousAt_leftNegativeCorrection
    (a q : ℂ) (N m : ℕ) :
    ContinuousAt (fun t : ℂ => cauchyLeftNegativeCorrection a q t N m) 0 := by
  unfold cauchyLeftNegativeCorrection
  dsimp only
  have hparameter : Continuous
      (fun t : ℂ => -a * t * q * (q ^ 2) ^ N) := by fun_prop
  have hfinite :=
    (continuous_finiteQPoch_parameter (q ^ 2) m).comp hparameter
  exact ((hfinite.mul continuous_const).div_const _).continuousAt

/-- The nonnegative right deformation is continuous at zero on the literal
quotient locus `(-a;q²)_n≠0`; its second denominator factor tends to one. -/
private theorem continuousAt_rightDeformationTerm
    (a q : ℂ) (n : ℕ)
    (hden : Upstream.finiteQPoch (-a) (q ^ 2) n ≠ 0) :
    ContinuousAt (fun t : ℂ => rightDeformationTerm a q t n) 0 := by
  unfold rightDeformationTerm
  have hparameter : Continuous
      (fun t : ℂ => a ^ 2 * q ^ 2 * t) := by fun_prop
  have hmoving :=
    (continuous_finiteQPoch_parameter (q ^ 2) n).comp hparameter
  have hquot : ContinuousAt
      (fun t : ℂ =>
        Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n /
          (Upstream.finiteQPoch (-a) (q ^ 2) n *
            Upstream.finiteQPoch (a ^ 2 * q ^ 2 * t) (q ^ 2) n)) 0 := by
    apply ContinuousAt.div continuousAt_const
      (continuous_const.mul hmoving).continuousAt
    simpa [Upstream.finiteQPoch] using hden
  exact (((hquot.mul continuousAt_const).mul
    (continuous_inverseParameterDeformation_parameter (q ^ 2) n).continuousAt).mul
      continuousAt_const)

/-- The strict-negative right deformation is continuous at zero on the
literal quotient locus `(-1/a;q²)_m≠0`.  Homogenization turns its moving
finite product and inverse deformation into ordinary polynomial maps. -/
private theorem continuousAt_rightNegativeDeformationTerm
    (a q : ℂ) (m : ℕ)
    (hden : Upstream.finiteQPoch (-1 / a) (q ^ 2) m ≠ 0) :
    ContinuousAt (fun t : ℂ => rightNegativeDeformationTerm a q t m) 0 := by
  unfold rightNegativeDeformationTerm
  have hparameter : Continuous (fun t : ℂ => q ^ 2 * t) := by fun_prop
  have hmoving :=
    (continuous_finiteQPoch_parameter (q ^ 2) m).comp hparameter
  have hquot : ContinuousAt
      (fun t : ℂ =>
        Upstream.finiteQPoch (-q ^ 2 / a) (q ^ 2) m /
          (Upstream.finiteQPoch (-1 / a) (q ^ 2) m *
            Upstream.finiteQPoch (q ^ 2 * t) (q ^ 2) m)) 0 := by
    apply ContinuousAt.div continuousAt_const
      (continuous_const.mul hmoving).continuousAt
    simpa [Upstream.finiteQPoch] using hden
  have hinverse : ContinuousAt
      (fun t : ℂ => inverseParameterDeformation (q ^ 2) (a ^ 2 * t) m) 0 :=
    (continuous_inverseParameterDeformation_parameter (q ^ 2) m).continuousAt.comp
      (by fun_prop)
  exact (((hquot.mul continuousAt_const).mul hinverse).mul continuousAt_const)

/-- The finite Bailey prefactor is continuous at the homogeneous endpoint.
The three fixed denominator prefixes are the exact finite shadows of
Bailey's product admissibility, and the moving fourth prefix tends to one. -/
private theorem continuousAt_finiteBaileyPrefactorCore
    (a q : ℂ) (N : ℕ)
    (hden :
      Upstream.finiteQPoch (a ^ 2 * (q ^ 2)) (q ^ 2) N *
        Upstream.finiteQPoch ((q ^ 2) / (a ^ 2)) (q ^ 2) N *
        Upstream.finiteQPoch q (q ^ 2) N ≠ 0) :
    ContinuousAt (fun t : ℂ => finiteBaileyPrefactorCore a q t N) 0 := by
  unfold finiteBaileyPrefactorCore
  dsimp only
  apply ContinuousAt.div
  · exact (((continuous_const.mul continuous_const).mul
      ((continuous_finiteQPoch_parameter (q ^ 2) N).comp
        (((continuous_const.mul continuous_const).mul continuous_id)))).mul
      continuous_const).continuousAt
  · exact (((continuous_const.mul continuous_const).mul continuous_const).mul
      ((continuous_finiteQPoch_parameter (q ^ 2) N).comp
        (((continuous_const.mul continuous_const).mul continuous_id)))).continuousAt
  · simpa [Upstream.finiteQPoch, mul_assoc] using hden

/-- The complete finite left deformation block is continuous at `t=0`.
This is a finite termwise argument: the positive and negative centered
indices are handled by their respective homogeneous cores and corrections. -/
theorem continuousAt_finiteLeftDeformationSum
    (a q : ℂ) (N : ℕ) (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun t : ℂ => finiteLeftDeformationSum a q t N) 0 := by
  unfold finiteLeftDeformationSum
  apply ContinuousAt.add
  · refine tendsto_finset_sum (Finset.range (N + 1)) (fun n hn => ?_)
    exact (continuousAt_leftDeformationTerm a q n).mul
      (continuousAt_leftPositiveCorrection a q N n hreg.q_ne_zero
        (hreg.leftPositiveCorrectionDen n (by simpa using Finset.mem_range.mp hn)))
  · refine tendsto_finset_sum (Finset.range N) (fun r hr => ?_)
    exact (continuousAt_leftNegativeDeformationTerm a q (r + 1)
      (hreg.leftNegativeCoreDen (r + 1) (by omega)
        (by simpa using Finset.mem_range.mp hr))).mul
      (continuousAt_leftNegativeCorrection a q N (r + 1))

/-- The complete finite right deformation block is continuous at `t=0`.
Its Cauchy corrections are independent of `t`, so only the two homogeneous
very-well-poised cores require endpoint denominator checks. -/
theorem continuousAt_finiteRightDeformationSum
    (a q : ℂ) (N : ℕ) (hreg : FiniteHomogeneousEndpointRegular a q N) :
    ContinuousAt (fun t : ℂ => finiteRightDeformationSum a q t N) 0 := by
  unfold finiteRightDeformationSum
  apply ContinuousAt.add
  · refine tendsto_finset_sum (Finset.range (N + 1)) (fun n hn => ?_)
    exact (continuousAt_rightDeformationTerm a q n
      (hreg.rightPositiveCoreDen n
        (by simpa using Finset.mem_range.mp hn))).mul continuousAt_const
  · refine tendsto_finset_sum (Finset.range N) (fun r hr => ?_)
    exact (continuousAt_rightNegativeDeformationTerm a q (r + 1)
      (hreg.rightNegativeCoreDen (r + 1) (by omega)
        (by simpa using Finset.mem_range.mp hr))).mul continuousAt_const

/-! ## Extension of the regular Watson identity to `t=0` -/

/-- The conventional terminating Watson regularity predicate after the exact
Entry 3.4.1 centered substitution.  Naming it makes the remaining
finite-exception problem visible without repeating the reciprocal parameter
tuple in every endpoint theorem. -/
def SpecializedWatsonRegularAt (a q : ℂ) (N : ℕ) (t : ℂ) : Prop :=
  let Q := q ^ 2
  WatsonFiniteRegular
    (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
    ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
    ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)

/-- Any cofinal sequence of regular nonzero Watson parameters transfers the
normalized finite deformation identity to `t=0`.  The proof takes limits of
the already-normalized equality; it does not instantiate Watson regularity
at zero and therefore does not confuse totalized `1/0` with Ramanujan's
homogeneous endpoint.  The sole remaining input is the independent eventual
regularity statement for the chosen sequence. -/
theorem finiteWatsonDeformationNormalized_zero_of_eventually_regular
    (a q : ℂ) (N : ℕ) (u : ℕ → ℂ)
    (hendpoint : FiniteHomogeneousEndpointRegular a q N)
    (hu : Tendsto u atTop (𝓝 0))
    (hregular : ∀ᶠ M in atTop,
      SpecializedWatsonRegularAt a q N (u M) ∧
        CenteredCauchyDeformationRegular a q (u M) N) :
    finiteBaileyPrefactorCore a q 0 N *
        finiteRightDeformationSum a q 0 N =
      finiteLeftDeformationSum a q 0 N := by
  have hpref := (continuousAt_finiteBaileyPrefactorCore a q N
    hendpoint.prefactorDen).tendsto.comp hu
  have hright :=
    (continuousAt_finiteRightDeformationSum a q N hendpoint).tendsto.comp hu
  have hleft :=
    (continuousAt_finiteLeftDeformationSum a q N hendpoint).tendsto.comp hu
  have heq : ∀ᶠ M in atTop,
      finiteBaileyPrefactorCore a q (u M) N *
          finiteRightDeformationSum a q (u M) N =
        finiteLeftDeformationSum a q (u M) N := by
    filter_upwards [hregular] with M hM
    exact finiteWatsonDeformationNormalized a q (u M) N hM.1 hM.2
  have heq' : ∀ᶠ M in atTop,
      finiteLeftDeformationSum a q (u M) N =
        finiteBaileyPrefactorCore a q (u M) N *
          finiteRightDeformationSum a q (u M) N :=
    heq.mono fun _ hM => hM.symm
  exact tendsto_nhds_unique (hpref.mul hright) (hleft.congr' heq')

end RNotes.PartII.Chapter03.Entry_3_4_1


