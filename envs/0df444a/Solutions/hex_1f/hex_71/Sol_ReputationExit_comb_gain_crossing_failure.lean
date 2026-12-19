-- Prove2me | solution 1 for ReputationExit.comb_gain_crossing_failure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:03:54.035909+00:00
-- url     : https://prove2.me/submissions/4b8f1056-92bd-4b68-a285-48826c2f12a7

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_7f.hex_37.Thm_ReputationExit_gain_cutoff_monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Theorems.hex_79.hex_77.Thm_ReputationExit_assumption_3_comparable_noise
import Mathlib.Analysis.Complex.ExponentialBounds
import Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference

set_option autoImplicit false



/-!
# Analytic estimates for first-order dominance with non-log-concave noise

Priors `p` with a log-derivative bound `|p'| ≤ (S + g) p`, `g ≥ 0` integrable, and noise `q` squeezed
between multiples of `exp (-|e|)`.
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real

noncomputable section

section ratio

variable {p p' g : ℝ → ℝ} {S G0 : ℝ}

lemma p'_meas (hpd : ∀ t, HasDerivAt p (p' t) t) : Measurable p' := by
  have : deriv p = p' := funext fun t => (hpd t).deriv
  rw [← this]; exact measurable_deriv p

/-- Ratio bound from the log-derivative bound. -/
lemma ratio_le (hpd : ∀ t, HasDerivAt p (p' t) t) (hp : ∀ t, 0 < p t) (hg : ∀ t, 0 ≤ g t)
    (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (t θ : ℝ) :
    p t ≤ p θ * exp (S * |t - θ| + G0) := by
  have hlog : ∀ x ∈ uIcc θ t, HasDerivAt (fun y => Real.log (p y)) (p' x / p x) x :=
    fun x _ => (hpd x).log (hp x).ne'
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hfm : AEStronglyMeasurable (fun x => p' x / p x) volume :=
    ((p'_meas hpd).div hpc.measurable).aestronglyMeasurable
  have hbd : ∀ x, ‖p' x / p x‖ ≤ S + g x := by
    intro x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp x), div_le_iff₀ (hp x)]
    exact hb x
  have : IsFiniteMeasure (volume.restrict (uIoc θ t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hSg : Integrable (fun x => S + g x) (volume.restrict (uIoc θ t)) :=
    (integrable_const S).add hgi.integrableOn
  have hint : IntervalIntegrable (fun x => p' x / p x) volume θ t := by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' hSg hfm.restrict (Eventually.of_forall hbd)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hint
  have h1 : Real.log (p t) - Real.log (p θ) ≤ S * |t - θ| + G0 := by
    rw [← hftc]
    calc (∫ x in θ..t, p' x / p x) ≤ ‖∫ x in θ..t, p' x / p x‖ := le_abs_self _
      _ ≤ ∫ x in uIoc θ t, ‖p' x / p x‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ x in uIoc θ t, (S + g x) := by
          refine setIntegral_mono_on ?_ hSg measurableSet_uIoc (fun x _ => hbd x)
          exact Integrable.mono' hSg (hfm.norm.restrict) (Eventually.of_forall fun x => by
            rw [norm_norm]; exact hbd x)
      _ = S * |t - θ| + ∫ x in uIoc θ t, g x := by
          rw [integral_add (integrable_const S) hgi.integrableOn, setIntegral_const,
            measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
            mul_comm]
      _ ≤ S * |t - θ| + G0 := by
          have := setIntegral_le_integral (s := uIoc θ t) hgi (Eventually.of_forall hg)
          linarith
  have h2 : Real.log (p t) ≤ Real.log (p θ) + (S * |t - θ| + G0) := by linarith
  calc p t = exp (Real.log (p t)) := (exp_log (hp t)).symm
    _ ≤ exp (Real.log (p θ) + (S * |t - θ| + G0)) := exp_le_exp.2 h2
    _ = p θ * exp (S * |t - θ| + G0) := by rw [exp_add, exp_log (hp θ)]

end ratio

section est

variable {p q : ℝ → ℝ} {S G0 c1 c2 ς : ℝ}

/-- Posterior mass below `θ` (unnormalized). -/
def NN (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p t * q ((x - t) / ς)
/-- Posterior mass above `θ` (unnormalized). -/
def UU (p q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p t * q ((x - t) / ς)
/-- Total posterior mass (unnormalized). -/
def ZZ (p q : ℝ → ℝ) (ς x : ℝ) : ℝ := ∫ t, p t * q ((x - t) / ς)

lemma exp_tail_Iic {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Iic θ, K * exp (a * (t - θ)) = K / a := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Iic ha, mul_div_assoc', mul_assoc, ← exp_add]
  simp

lemma exp_tail_Ioi {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    ∫ t in Ioi θ, K * exp (-(a * (t - θ))) = K / a := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this, integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]
  have h : exp (a * θ) * exp (-a * θ) = 1 := by rw [← exp_add]; simp
  calc K * exp (a * θ) * (exp (-a * θ) / a) = K * (exp (a * θ) * exp (-a * θ)) / a := by ring
    _ = K / a := by rw [h, mul_one]

lemma exp_tail_Iic_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (a * (t - θ))) (Iic θ) := by
  have : (fun t => K * exp (a * (t - θ))) = fun t => (K * exp (-(a * θ))) * exp (a * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Iic ha θ).const_mul _

lemma exp_tail_Ioi_int {a : ℝ} (ha : 0 < a) (θ K : ℝ) :
    IntegrableOn (fun t => K * exp (-(a * (t - θ)))) (Ioi θ) := by
  have : (fun t => K * exp (-(a * (t - θ)))) = fun t => (K * exp (a * θ)) * exp ((-a) * t) := by
    funext t; rw [mul_assoc, ← exp_add]; ring_nf
  rw [this]; exact (integrableOn_exp_mul_Ioi (by linarith) θ).const_mul _

variable (hp : ∀ t, 0 < p t) (hpi : Integrable p)
  (hqc : Continuous q) (hc1 : 0 < c1)
  (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + G0))
  (hς : 0 < ς) (hS : 0 ≤ S) (hSς : S * ς ≤ 1 / 4)

include hc1 hlo in
lemma q_pos (e : ℝ) : 0 < q e := lt_of_lt_of_le (by positivity) (hlo e)

include hc1 hlo hhi in
lemma c2_pos : 0 < c2 := by
  have h := (hlo 0).trans (hhi 0)
  have h1 : 0 < c1 * exp (-|(0:ℝ)|) := by positivity
  exact pos_of_mul_pos_left (lt_of_lt_of_le h1 h) (exp_pos _).le

include hc1 hlo hhi in
lemma q_le (e : ℝ) : q e ≤ c2 :=
  (hhi e).trans (by
    have := c2_pos hc1 hlo hhi
    exact (mul_le_iff_le_one_right this).2 (exp_le_one_iff.2 (by simp [abs_nonneg])))

include hqc hpi hc1 hlo hhi in
lemma pq_int (x : ℝ) : Integrable (fun t => p t * q ((x - t) / ς)) := by
  refine hpi.mul_bdd (c := c2) ?_ (Eventually.of_forall fun t => ?_)
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (q_pos hc1 hlo _)]; exact q_le hc1 hlo hhi _

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass below `θ` when `θ ≤ x`. -/
lemma NN_le {x θ : ℝ} (hθ : θ ≤ x) :
    NN p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((x - θ) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((x - θ) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Iic θ, p t * q ((x - t) / ς) ≤ K * exp ((1 / ς - S) * (t - θ)) := by
    intro t ht
    have ht' : t ≤ θ := ht
    have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonneg hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
          rw [exp_add (S * -(t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((x - θ) / ς) + (1 / ς - S) * (t - θ)) := by
          congr 2; field_simp; ring
      _ = K * exp ((1 / ς - S) * (t - θ)) := by
          rw [hK, exp_add (G0 + -((x - θ) / ς)), exp_add G0]; ring
  have hle : NN p q ς x θ ≤ K / (1 / ς - S) := by
    rw [NN, ← exp_tail_Iic ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Iic_int ha θ K) measurableSet_Iic hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hqc hpi hc1 hlo hhi hrat hς hSς in
/-- Mass above `θ` when `x ≤ θ`. -/
lemma UU_le {x θ : ℝ} (hθ : x ≤ θ) :
    UU p q ς x θ ≤ 4 / 3 * ς * (p θ * exp G0 * c2 * exp (-((θ - x) / ς))) := by
  have hc2 := c2_pos hc1 hlo hhi
  set K := p θ * exp G0 * c2 * exp (-((θ - x) / ς)) with hK
  have hK0 : 0 ≤ K := by have := hp θ; positivity
  have ha : 0 < 1 / ς - S := by
    have : S < 1 / ς := by rw [lt_div_iff₀ hς]; linarith
    linarith
  have hpt : ∀ t ∈ Ioi θ, p t * q ((x - t) / ς) ≤ K * exp (-((1 / ς - S) * (t - θ))) := by
    intro t ht
    have ht' : θ < t := ht
    have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
    have h1 := hrat t θ
    rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
    have h2 := hhi ((x - t) / ς)
    rw [abs_of_nonpos hxt] at h2
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
          mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
      _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
          rw [exp_add (S * (t - θ) + G0)]; ring
      _ = p θ * c2 * exp (G0 + -((θ - x) / ς) + -((1 / ς - S) * (t - θ))) := by
          congr 2; field_simp; ring
      _ = K * exp (-((1 / ς - S) * (t - θ))) := by
          rw [hK, exp_add (G0 + -((θ - x) / ς)), exp_add G0]; ring
  have hle : UU p q ς x θ ≤ K / (1 / ς - S) := by
    rw [UU, ← exp_tail_Ioi ha θ K]
    exact setIntegral_mono_on (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (exp_tail_Ioi_int ha θ K) measurableSet_Ioi hpt
  refine hle.trans ?_
  rw [div_le_iff₀ ha]
  have : 1 / ς * ς = 1 := by field_simp
  nlinarith [mul_nonneg hK0 hς.le]

include hp hc1 hlo hhi hrat hς hSς in
/-- Points below `θ ≤ x` carry at most the weight bound at `θ`. -/
lemma supA {x θ t : ℝ} (hθ : θ ≤ x) (ht : t ≤ θ) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by
  have hxt : 0 ≤ (x - t) / ς := div_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonpos (by linarith : t - θ ≤ 0)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonneg hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * -(t - θ) + G0 + -((x - t) / ς) ≤ G0 + -((x - θ) / ς) := by
    have : S * (θ - t) ≤ (θ - t) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : (x - t) / ς = (x - θ) / ς + (θ - t) / ς := by field_simp; ring
    rw [e]; nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * -(t - θ) + G0)) * (c2 * exp (-((x - t) / ς))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * -(t - θ) + G0 + -((x - t) / ς)) := by
        rw [exp_add (S * -(t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((x - θ) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((x - θ) / ς)) := by rw [exp_add]; ring

include hp hc1 hlo hhi hrat hς hSς in
/-- Points above `θ ≥ x` carry at most the weight bound at `θ`. -/
lemma supB {x θ t : ℝ} (hθ : x ≤ θ) (ht : θ ≤ t) :
    p t * q ((x - t) / ς) ≤ p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by
  have hxt : (x - t) / ς ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hς.le
  have h1 := hrat t θ
  rw [abs_of_nonneg (by linarith : 0 ≤ t - θ)] at h1
  have h2 := hhi ((x - t) / ς)
  rw [abs_of_nonpos hxt] at h2
  have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
  have hc2 := c2_pos hc1 hlo hhi
  have hex : S * (t - θ) + G0 + -(-((x - t) / ς)) ≤ G0 + -((θ - x) / ς) := by
    have : S * (t - θ) ≤ (t - θ) / ς := by
      rw [le_div_iff₀ hς]; nlinarith
    have e : -((x - t) / ς) = (θ - x) / ς + (t - θ) / ς := by field_simp; ring
    rw [neg_neg, show (x - t) / ς = -((θ - x) / ς + (t - θ) / ς) by rw [← e, neg_neg]]
    nlinarith
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * (t - θ) + G0)) * (c2 * exp (-(-((x - t) / ς)))) :=
        mul_le_mul h1 h2 hq0 (by have := hp θ; positivity)
    _ = p θ * c2 * exp (S * (t - θ) + G0 + -(-((x - t) / ς))) := by
        rw [exp_add (S * (t - θ) + G0)]; ring
    _ ≤ p θ * c2 * exp (G0 + -((θ - x) / ς)) := by
        have := hp θ
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hex) (by positivity)
    _ = p θ * exp G0 * c2 * exp (-((θ - x) / ς)) := by rw [exp_add]; ring

include hp hqc hpi hc1 hlo hhi hrat hς hSς hS in
/-- Every weight is controlled by the total mass. -/
lemma sup_le_ZZ (x t0 : ℝ) :
    p t0 * q ((x - t0) / ς) ≤ c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by
  have hc2 := c2_pos hc1 hlo hhi
  set e0 := (x - t0) / ς
  set m := p t0 * c1 * exp (-|e0|) * exp (-(5 / 4 + G0)) with hm
  have hm0 : 0 ≤ m := by have := hp t0; positivity
  have hpt : ∀ t ∈ Icc (t0 - ς) (t0 + ς), m ≤ p t * q ((x - t) / ς) := by
    intro t ht
    have hd : |t0 - t| ≤ ς := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h1 := hrat t0 t
    have hSd : S * |t0 - t| ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hd hS) hSς
    have hpt : p t0 * exp (-(1 / 4 + G0)) ≤ p t := by
      have : p t0 ≤ p t * exp (1 / 4 + G0) :=
        h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (hp t).le)
      calc p t0 * exp (-(1 / 4 + G0)) ≤ p t * exp (1 / 4 + G0) * exp (-(1 / 4 + G0)) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = p t := by rw [mul_assoc, ← exp_add]; simp
    have het : |(x - t) / ς| ≤ |e0| + 1 := by
      have e : (x - t) / ς = e0 + (t0 - t) / ς := by simp only [e0]; field_simp; ring
      rw [e]
      have : |(t0 - t) / ς| ≤ 1 := by
        rw [abs_div, abs_of_pos hς, div_le_one hς]; exact hd
      exact (abs_add_le _ _).trans (by linarith)
    have hq := hlo ((x - t) / ς)
    have hq' : c1 * exp (-|e0|) * exp (-1) ≤ q ((x - t) / ς) := by
      refine le_trans ?_ hq
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc1.le
    calc m = (p t0 * exp (-(1 / 4 + G0))) * (c1 * exp (-|e0|) * exp (-1)) := by
          rw [hm]; rw [show -(5 / 4 + G0) = -(1 / 4 + G0) + -1 by ring, exp_add]; ring
      _ ≤ p t * q ((x - t) / ς) := mul_le_mul hpt hq' (by positivity) (hp t).le
  have hpq0 : ∀ t, 0 ≤ p t * q ((x - t) / ς) := fun t =>
    mul_nonneg (hp t).le (q_pos hc1 hlo _).le
  have hint := pq_int hpi hqc hc1 hlo hhi (ς := ς) x
  have hZ : 2 * ς * m ≤ ZZ p q ς x := by
    have h1 : ∫ t in Icc (t0 - ς) (t0 + ς), m ≤ ∫ t in Icc (t0 - ς) (t0 + ς), p t * q ((x - t) / ς) :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc])) hint.integrableOn
        measurableSet_Icc hpt
    have h2 := setIntegral_le_integral (s := Icc (t0 - ς) (t0 + ς)) hint (Eventually.of_forall hpq0)
    rw [setIntegral_const, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h1
    rw [ZZ]
    nlinarith
  have hq0 := hhi e0
  calc p t0 * q e0 ≤ p t0 * (c2 * exp (-|e0|)) := mul_le_mul_of_nonneg_left hq0 (hp t0).le
    _ = c2 / c1 * exp (5 / 4 + G0) * m := by
        have h : exp (5 / 4 + G0) * exp (-(5 / 4 + G0)) = 1 := by rw [← exp_add]; simp
        calc p t0 * (c2 * exp (-|e0|))
            = c2 / c1 * (exp (5 / 4 + G0) * exp (-(5 / 4 + G0))) * (p t0 * c1 * exp (-|e0|)) := by
              rw [h]; field_simp
          _ = c2 / c1 * exp (5 / 4 + G0) * m := by rw [hm]; ring
    _ ≤ c2 / c1 * exp (5 / 4 + G0) * (ZZ p q ς x / (2 * ς)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]; linarith
    _ = c2 / c1 * exp (5 / 4 + G0) / (2 * ς) * ZZ p q ς x := by ring

end est

end

end ReputationExit.FX



/-!
# Derivatives of posterior masses and integration by parts
-/

namespace ReputationExit.FX

open MeasureTheory Set Filter Topology Real Metric

noncomputable section

section deriv

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd in
lemma q_cont : Continuous q := continuous_iff_continuousAt.2 fun e => (hqd e).continuousAt

include hqd in
lemma q'_meas : Measurable q' := p'_meas hqd

lemma hasDerivAt_qs (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun x => q ((x - t) / ς)) (q' ((x - t) / ς) / ς) x := by
  have h : HasDerivAt (fun x : ℝ => (x - t) / ς) (1 / ς) x :=
    ((hasDerivAt_id x).sub_const t).div_const ς
  have := (hqd ((x - t) / ς)).comp x h
  rw [show q' ((x - t) / ς) / ς = q' ((x - t) / ς) * (1 / ς) by ring]
  exact this

include hpi hp hqd hq'b hς hc1 hlo hhi in
/-- Differentiation under the integral sign for the posterior masses. -/
lemma hasDerivAt_wint (s : Set ℝ) (x0 : ℝ) :
    HasDerivAt (fun x => ∫ t in s, p t * q ((x - t) / ς))
      (∫ t in s, p t * (q' ((x0 - t) / ς) / ς)) x0 := by
  have hqc := q_cont hqd
  have hpm : AEStronglyMeasurable p (volume.restrict s) := hpi.aestronglyMeasurable.restrict
  have hFm : ∀ x, AEStronglyMeasurable (fun t => p t * q ((x - t) / ς)) (volume.restrict s) :=
    fun x => hpm.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _)).aestronglyMeasurable
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hbound : ∀ x t, ‖p t * (q' ((x - t) / ς) / ς)‖ ≤ p t * (Q' / ς) := by
    intro x t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le
  have hbi : Integrable (fun t => p t * (Q' / ς)) (volume.restrict s) :=
    (hpi.mul_const _).integrableOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict s)
    (F := fun x t => p t * q ((x - t) / ς)) (F' := fun x t => p t * (q' ((x - t) / ς) / ς))
    (bound := fun t => p t * (Q' / ς)) univ_mem (Eventually.of_forall hFm) ?_ ?_
    (Eventually.of_forall fun t x _ => hbound x t) hbi
    (Eventually.of_forall fun t x _ => (hasDerivAt_qs hqd x t).const_mul (p t))).2
  · exact (pq_int hpi hqc hc1 hlo hhi x0).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable

end deriv

section ibp

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hpi hpd hpP hg hgi hb hqd hc1 hlo hhi in
lemma p'q_int (x : ℝ) : Integrable (fun t => p' t * q ((x - t) / ς)) := by
  have hqc := q_cont hqd
  have hc2 := c2_pos hc1 hlo hhi
  refine Integrable.mono' ((hpi.const_mul (c2 * S)).add (hgi.const_mul (c2 * P))) ?_
    (Eventually.of_forall fun t => ?_)
  · exact ((p'_meas hpd).mul (hqc.measurable.comp
      ((measurable_const.sub measurable_id).div_const _))).aestronglyMeasurable
  · have hq := q_le hc1 hlo hhi ((x - t) / ς)
    have hq0 := (q_pos hc1 hlo ((x - t) / ς)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have h1 : |p' t| * q ((x - t) / ς) ≤ (S + g t) * p t * c2 :=
      mul_le_mul (hb t) hq hq0 ((abs_nonneg _).trans (hb t))
    have h2 : g t * p t ≤ g t * P := mul_le_mul_of_nonneg_left (hpP t) (hg t)
    show |p' t| * q ((x - t) / ς) ≤ c2 * S * p t + c2 * P * g t
    nlinarith

include hpi hp hqd hq'b hς in
lemma pq'_int (s : Set ℝ) (x : ℝ) :
    IntegrableOn (fun t => p t * (q' ((x - t) / ς) / ς)) s := by
  have hpm : AEStronglyMeasurable p volume := hpi.aestronglyMeasurable
  refine (Integrable.mono' (hpi.mul_const (Q' / ς)) ?_ (Eventually.of_forall fun t => ?_)).integrableOn
  · exact hpm.mul (((q'_meas hqd).comp
      ((measurable_const.sub measurable_id).div_const _)).div_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp t), abs_div, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hq'b _) hς.le) (hp t).le

include hp hpP hc1 hlo hhi hς in
lemma tend_atBot (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atBot (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (x - t) / ς) atBot atTop :=
    (tendsto_atTop_add_const_left _ x tendsto_neg_atBot_atTop |>.congr (fun t => by ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atBot (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    simpa using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

include hp hpP hc1 hlo hhi hς in
lemma tend_atTop (x : ℝ) : Tendsto (fun t => p t * q ((x - t) / ς)) atTop (𝓝 0) := by
  have hc2 := c2_pos hc1 hlo hhi
  have h1 : Tendsto (fun t : ℝ => (t - x) / ς) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-x) tendsto_id |>.congr (fun t => by simp only [id]; ring)).atTop_div_const hς
  have h2 : Tendsto (fun t : ℝ => P * (c2 * exp (-|(x - t) / ς|))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_abs_atTop_atTop.comp h1)).const_mul c2
    have e : ∀ t : ℝ, |(t - x) / ς| = |(x - t) / ς| := fun t => by
      rw [← abs_neg]; congr 1; ring
    simpa [Function.comp_def, e] using this.const_mul P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun t => mul_nonneg (hp t).le (q_pos hc1 hlo _).le) (fun t => ?_)
  exact mul_le_mul (hpP t) (hhi _) (q_pos hc1 hlo _).le ((hp t).le.trans (hpP t))

lemma hasDerivAt_qt (hqd : ∀ e, HasDerivAt q (q' e) e) (x t : ℝ) :
    HasDerivAt (fun t => q ((x - t) / ς)) (-(q' ((x - t) / ς) / ς)) t := by
  have h : HasDerivAt (fun t : ℝ => (x - t) / ς) (-1 / ς) t := by
    simpa using ((hasDerivAt_id t).const_sub x).div_const ς
  have := (hqd ((x - t) / ς)).comp t h
  rw [show -(q' ((x - t) / ς) / ς) = q' ((x - t) / ς) * (-1 / ς) by ring]
  exact this

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts below `θ`. -/
lemma ibp_Iic (x θ : ℝ) :
    ∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) =
      -(p θ * q ((x - θ) / ς)) + ∫ t in Iic θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Iic_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Iic θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Iic
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atBot hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Iic θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Iic θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi in
/-- Integration by parts above `θ`. -/
lemma ibp_Ioi (x θ : ℝ) :
    ∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) =
      p θ * q ((x - θ) / ς) + ∫ t in Ioi θ, p' t * q ((x - t) / ς) := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hcont : Continuous (fun t => p t * q ((x - t) / ς)) :=
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := θ) (u := p) (u' := p')
    (v := fun t => q ((x - t) / ς)) (v' := fun t => -(q' ((x - t) / ς) / ς))
    (a' := p θ * q ((x - θ) / ς)) (b' := 0)
    (fun t _ => hpd t) (fun t _ => hasDerivAt_qt hqd x t)
    (by
      have := (pq'_int hpi hp hqd hq'b hς (Ioi θ) x).neg
      refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [Pi.mul_apply])
    ((p'q_int hpi hpd hpP hg hgi hb hqd hc1 hlo hhi x).integrableOn)
    ((hcont.tendsto θ).mono_left nhdsWithin_le_nhds)
    (tend_atTop hp hpP hς hc1 hlo hhi x)
  have e : ∫ t in Ioi θ, p t * -(q' ((x - t) / ς) / ς) =
      -∫ t in Ioi θ, p t * (q' ((x - t) / ς) / ς) := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [e] at key
  linarith

end ibp


end

end ReputationExit.FX


/-!
# QS1: derivative of the Laplacian cutoff belief along the noise parametrization

`H(e) = N(y(e), Q(e)) / Z(y(e))` with `y(e) = Q(e) + ς e`, `Q` the noise cdf.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real Asymptotics ReputationExit.FX

noncomputable section

/-- The noise cdf. -/
def Qc (q : ℝ → ℝ) (e : ℝ) : ℝ := ∫ u in Iic e, q u

/-- The cutoff signal whose threshold state is `Qc e`. -/
def yy (q : ℝ → ℝ) (ς e : ℝ) : ℝ := Qc q e + ς * e

lemma Qc_hasDerivAt {q : ℝ → ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (Qc q) (q e) e := by
  have h : ∀ x, Qc q x = Qc q 0 + ∫ u in (0 : ℝ)..x, q u := by
    intro x
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := 0) (b := x)
      hqi.integrableOn hqi.integrableOn
    unfold Qc; linarith
  have h2 : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, q u) (q e) e :=
    intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
  have h3 := h2.const_add (Qc q 0)
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun x => h x)

lemma yy_hasDerivAt {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (e : ℝ) :
    HasDerivAt (yy q ς) (q e + ς) e := by
  have h1 : HasDerivAt (fun x => ς * x) (ς * 1) e := (hasDerivAt_id e).const_mul ς
  have := (Qc_hasDerivAt hqc hqi e).add h1
  rw [mul_one] at this
  exact this

lemma yy_sub {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (e : ℝ) : (yy q ς e - Qc q e) / ς = e := by
  unfold yy; field_simp; ring

section comp

variable {p q q' : ℝ → ℝ} {Q' ς c1 c2 P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpc : Continuous p) (hpP : ∀ t, p t ≤ P)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqd hq'b in
lemma q_lip (a b : ℝ) : |q a - q b| ≤ Q' * |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := q') (s := univ)
    (fun x _ => (hqd x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact hq'b x)
    convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- A remainder bounded by a product of two small increments is `o(e - e0)`. -/
lemma hasDerivAt_zero_of_bound {D X T : ℝ → ℝ} {e0 X' T' K : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) (h0 : D e0 = 0)
    (hD : ∀ e, |D e| ≤ K * (|T e - T e0| * |X e - X e0|)) : HasDerivAt D 0 e0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [h0, sub_zero, smul_eq_mul, mul_zero]
  have hXo : (fun e => X e - X e0) =O[𝓝 e0] (fun e => e - e0) := hX.isBigO_sub
  have hTo : (fun e => T e - T e0) =o[𝓝 e0] (fun _ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    have := (hT.continuousAt.tendsto).sub_const (T e0)
    simpa using this
  have hprod := hTo.mul_isBigO hXo
  simp only [one_mul] at hprod
  refine IsBigO.trans_isLittleO ?_ hprod
  refine IsBigO.of_bound K (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact hD e

include hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi in
/-- Chain rule for the unnormalized mass below a moving threshold at a moving signal. -/
lemma hasDerivAt_NN_comp {X T : ℝ → ℝ} {e0 X' T' : ℝ} (hX : HasDerivAt X X' e0)
    (hT : HasDerivAt T T' e0) :
    HasDerivAt (fun e => NN p q ς (X e) (T e))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X' +
        p (T e0) * q ((X e0 - T e0) / ς) * T') e0 := by
  have hqc := q_cont hqd
  set f : ℝ → ℝ → ℝ := fun x t => p t * q ((x - t) / ς) with hf
  have hfc : ∀ x, Continuous (f x) := fun x =>
    hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hfi : ∀ x, Integrable (f x) := fun x => pq_int hpi hqc hc1 hlo hhi x
  -- split
  have hsplit : ∀ e, NN p q ς (X e) (T e) = NN p q ς (X e) (T e0) +
      ((∫ t in (T e0)..(T e), f (X e0) t) + ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) := by
    intro e
    have h1 := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := f (X e)) (a := T e0)
      (b := T e) (hfi _).integrableOn (hfi _).integrableOn
    have h2 : ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t) =
        (∫ t in (T e0)..(T e), f (X e) t) - ∫ t in (T e0)..(T e), f (X e0) t :=
      intervalIntegral.integral_sub ((hfc _).intervalIntegrable _ _) ((hfc _).intervalIntegrable _ _)
    unfold NN
    rw [h2]
    simp only [hf] at h1 ⊢
    linarith
  -- part 1
  have hA : HasDerivAt (fun e => NN p q ς (X e) (T e0))
      ((∫ t in Iic (T e0), p t * (q' ((X e0 - t) / ς) / ς)) * X') e0 :=
    (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi (Iic (T e0)) (X e0)).comp e0 hX
  -- part 2: FTC
  have hB0 : HasDerivAt (fun u => ∫ t in (T e0)..u, f (X e0) t) (f (X e0) (T e0)) (T e0) :=
    intervalIntegral.integral_hasDerivAt_right ((hfc _).intervalIntegrable _ _)
      ((hfc _).stronglyMeasurableAtFilter _ _) (hfc _).continuousAt
  have hB : HasDerivAt (fun e => ∫ t in (T e0)..(T e), f (X e0) t) (f (X e0) (T e0) * T') e0 :=
    hB0.comp e0 hT
  -- part 3: remainder
  have hQ : 0 ≤ Q' := (abs_nonneg _).trans (hq'b 0)
  have hP : 0 ≤ P := (hp 0).le.trans (hpP 0)
  have hC : HasDerivAt (fun e => ∫ t in (T e0)..(T e), (f (X e) t - f (X e0) t)) 0 e0 := by
    refine hasDerivAt_zero_of_bound (K := P * (Q' / ς)) hX hT (by simp) (fun e => ?_)
    have hb : ∀ t, ‖f (X e) t - f (X e0) t‖ ≤ P * (Q' / ς) * |X e - X e0| := by
      intro t
      simp only [hf, Real.norm_eq_abs]
      rw [← mul_sub, abs_mul, abs_of_pos (hp t)]
      have hl := q_lip hqd hq'b ((X e - t) / ς) ((X e0 - t) / ς)
      have h3 : |(X e - t) / ς - (X e0 - t) / ς| = |X e - X e0| / ς := by
        rw [← sub_div, abs_div, abs_of_pos hς]; ring_nf
      rw [h3] at hl
      calc p t * |q ((X e - t) / ς) - q ((X e0 - t) / ς)| ≤ P * (Q' * (|X e - X e0| / ς)) :=
            mul_le_mul (hpP t) hl (abs_nonneg _) hP
        _ = P * (Q' / ς) * |X e - X e0| := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T e0) (b := T e)
      (fun t _ => hb t)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ P * (Q' / ς) * |X e - X e0| * |T e - T e0| := this
      _ = P * (Q' / ς) * (|T e - T e0| * |X e - X e0|) := by ring
  have hsum := hA.add (hB.add hC)
  simp only [add_zero] at hsum
  have := hsum.congr_of_eventuallyEq (Eventually.of_forall fun e => hsplit e)
  simpa [hf] using this

end comp

section main

variable {p p' g q q' : ℝ → ℝ} {Q' ς c1 c2 S P : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g)
  (hb : ∀ t, |p' t| ≤ (S + g t) * p t)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q)

/-- `A`: the prior-slope integral below the threshold. -/
def AA (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Iic θ, p' t * q ((x - t) / ς)
/-- `B`: the prior-slope integral above the threshold. -/
def BB (p' q : ℝ → ℝ) (ς x θ : ℝ) : ℝ := ∫ t in Ioi θ, p' t * q ((x - t) / ς)

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the unnormalized mass below the cutoff threshold along `e`. -/
lemma hasDerivAt_Nt (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e))
      (-(ς * p (Qc q e0) * q e0) + (q e0 + ς) * AA p' q ς (yy q ς e0) (Qc q e0)) e0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have h := hasDerivAt_NN_comp hpi hp hpc hpP hqd hq'b hς hc1 hlo hhi
    (yy_hasDerivAt (ς := ς) hqc hqi e0) (Qc_hasDerivAt hqc hqi e0)
  rw [ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi, yy_sub hς] at h
  refine h.congr_deriv ?_
  unfold AA; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- Derivative of the total unnormalized mass along `e`. -/
lemma hasDerivAt_Zt (e0 : ℝ) :
    HasDerivAt (fun e => ZZ p q ς (yy q ς e))
      ((q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0))) e0 := by
  have hqc := q_cont hqd
  have h := (hasDerivAt_wint hpi hp hqd hq'b hς hc1 hlo hhi univ (yy q ς e0)).comp e0
    (yy_hasDerivAt (ς := ς) hqc hqi e0)
  simp only [Measure.restrict_univ] at h
  set x0 := yy q ς e0
  set θ0 := Qc q e0
  have hint : Integrable (fun t => p t * (q' ((x0 - t) / ς) / ς)) := by
    have := pq'_int hpi hp hqd hq'b hς univ x0
    simpa using this
  have hsplit : ∫ t, p t * (q' ((x0 - t) / ς) / ς) =
      (∫ t in Iic θ0, p t * (q' ((x0 - t) / ς) / ς)) +
        ∫ t in Ioi θ0, p t * (q' ((x0 - t) / ς) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
  rw [hsplit, ibp_Iic hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi,
    ibp_Ioi hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi] at h
  refine h.congr_deriv ?_
  unfold AA BB; ring

include hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi in
/-- **Derivative of the Laplacian cutoff belief.** With `N = NN`, `Z = ZZ`, `A = AA`, `B = BB`
evaluated at the signal `y(e)` and threshold `Q(e)`:
`d/de (N/Z) = (-ς p(Q(e)) q(e) Z + (q(e)+ς)(A Z - N (A+B))) / Z²`. -/
theorem hasDerivAt_belief (e0 : ℝ) :
    HasDerivAt (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e))
      ((-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2) e0 := by
  have hqc := q_cont hqd
  have hZ : ZZ p q ς (yy q ς e0) ≠ 0 := by
    unfold ZZ
    refine (integral_pos_iff_support_of_nonneg (fun t => (mul_pos (hp t) (q_pos hc1 hlo _)).le)
      (pq_int hpi hqc hc1 hlo hhi _)).2 ?_ |>.ne'
    have : Function.support (fun t => p t * q ((yy q ς e0 - t) / ς)) = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  have h := (hasDerivAt_Nt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0).div
    (hasDerivAt_Zt hpi hp hpd hpP hg hgi hb hqd hq'b hς hc1 hlo hhi hqi e0) hZ
  refine h.congr_deriv ?_
  ring

end main

end

end ReputationExit.QS


/-!
# QS2: the covariance term of the Laplacian-belief derivative is small for priors whose score is
Lipschitz up to a part of small total mass.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma two_sided_exp {b : ℝ} (hb : 0 < b) (θ K : ℝ) :
    Integrable (fun t => K * exp (-(b * |t - θ|))) ∧
      ∫ t, K * exp (-(b * |t - θ|)) = 2 * K / b := by
  have hIic : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (b * (t - θ))) (Iic θ) := by
    intro t ht
    simp only [mem_Iic] at ht
    simp only
    rw [abs_of_nonpos (by linarith)]; ring_nf
  have hIoi : EqOn (fun t => K * exp (-(b * |t - θ|))) (fun t => K * exp (-(b * (t - θ)))) (Ioi θ) := by
    intro t ht
    simp only [mem_Ioi] at ht
    simp only
    rw [abs_of_pos (by linarith)]
  have i1 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Iic θ) :=
    (exp_tail_Iic_int hb θ K).congr_fun hIic.symm measurableSet_Iic
  have i2 : IntegrableOn (fun t => K * exp (-(b * |t - θ|))) (Ioi θ) :=
    (exp_tail_Ioi_int hb θ K).congr_fun hIoi.symm measurableSet_Ioi
  have hint : Integrable (fun t => K * exp (-(b * |t - θ|))) := by
    have := i1.union i2
    rw [Iic_union_Ioi, integrableOn_univ] at this
    exact this
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic hIic,
    setIntegral_congr_fun measurableSet_Ioi hIoi, exp_tail_Iic hb, exp_tail_Ioi hb]
  ring

section bounds

variable {p q : ℝ → ℝ} {S Ω c2 ς : ℝ}

lemma w_le (hp : ∀ t, 0 < p t) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
    (hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω)) (hς : 0 < ς) (hc2 : 0 ≤ c2)
    (hqn : ∀ e, 0 ≤ q e) (x θ t : ℝ) :
    p t * q ((x - t) / ς) ≤
      p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
  have h1 : q ((x - t) / ς) ≤ c2 * exp (-(|x - t| / ς)) := by
    have := hhi ((x - t) / ς)
    rwa [abs_div, abs_of_pos hς] at this
  have hq0 : 0 ≤ c2 * exp (-(|x - t| / ς)) := by positivity
  have h2 : |t - θ| ≤ |x - t| + |x - θ| := by
    calc |t - θ| = |(x - θ) - (x - t)| := by ring_nf
      _ ≤ |x - θ| + |x - t| := abs_sub _ _
      _ = |x - t| + |x - θ| := by ring
  calc p t * q ((x - t) / ς) ≤ (p θ * exp (S * |t - θ| + Ω)) * (c2 * exp (-(|x - t| / ς))) :=
        mul_le_mul (hrat t θ) h1 (hqn _) (mul_nonneg (hp θ).le (exp_pos _).le)
    _ = p θ * c2 * exp (S * |t - θ| + Ω - |x - t| / ς) := by
        rw [sub_eq_add_neg (S * |t - θ| + Ω), exp_add (S * |t - θ| + Ω)]; ring
    _ ≤ p θ * c2 * exp (Ω + |x - θ| / ς - (1 / ς - S) * |t - θ|) := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (mul_nonneg (hp θ).le hc2)
        have : |t - θ| / ς ≤ |x - t| / ς + |x - θ| / ς := by
          rw [← add_div]; exact div_le_div_of_nonneg_right h2 hς.le
        have e1 : (1 / ς - S) * |t - θ| = |t - θ| / ς - S * |t - θ| := by ring
        rw [e1]; linarith
    _ = p θ * c2 * exp (Ω + |x - θ| / ς) * exp (-((1 / ς - S) * |t - θ|)) := by
        rw [mul_assoc (p θ * c2), ← exp_add]; ring_nf

lemma abs_exp_le {a : ℝ} (ha : 0 < a) (r : ℝ) :
    |r| * exp (-(a * |r|)) ≤ 2 / a * exp (-(a / 2 * |r|)) := by
  have h1 : a / 2 * |r| ≤ exp (a / 2 * |r|) := by
    have := add_one_le_exp (a / 2 * |r|); linarith
  have h2 : |r| ≤ 2 / a * exp (a / 2 * |r|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  calc |r| * exp (-(a * |r|)) ≤ 2 / a * exp (a / 2 * |r|) * exp (-(a * |r|)) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = 2 / a * exp (-(a / 2 * |r|)) := by
        rw [mul_assoc, ← exp_add]; ring_nf

lemma int_absw {w : ℝ → ℝ} {K0 a θ : ℝ} (ha : 0 < a) (hK : 0 ≤ K0) (hwm : Continuous w)
    (hw0 : ∀ t, 0 ≤ w t) (hw : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|))) :
    Integrable (fun t => |t - θ| * w t) ∧ ∫ t, |t - θ| * w t ≤ 8 * K0 / a ^ 2 := by
  have hb : ∀ t, |t - θ| * w t ≤ (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by
    intro t
    calc |t - θ| * w t ≤ |t - θ| * (K0 * exp (-(a * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _)
      _ = K0 * (|t - θ| * exp (-(a * |t - θ|))) := by ring
      _ ≤ K0 * (2 / a * exp (-(a / 2 * |t - θ|))) :=
          mul_le_mul_of_nonneg_left (abs_exp_le ha _) hK
      _ = (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) := by ring
  obtain ⟨hi, hv⟩ := two_sided_exp (b := a / 2) (by linarith) θ (2 * K0 / a)
  have hm : AEStronglyMeasurable (fun t => |t - θ| * w t) volume :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).mul hwm).aestronglyMeasurable
  have hint : Integrable (fun t => |t - θ| * w t) :=
    Integrable.mono' hi hm (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw0 t))]; exact hb t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |t - θ| * w t ≤ ∫ t, (2 * K0 / a) * exp (-(a / 2 * |t - θ|)) :=
        integral_mono hint hi hb
    _ = 8 * K0 / a ^ 2 := by rw [hv]; field_simp; ring

lemma int_s2w {w s2 : ℝ → ℝ} {K0 Ω : ℝ} (hwm : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hw : ∀ t, w t ≤ K0) (hs2 : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω) :
    Integrable (fun t => |s2 t| * w t) ∧ ∫ t, |s2 t| * w t ≤ K0 * Ω := by
  have hK : 0 ≤ K0 := (hw0 0).trans (hw 0)
  have hint : Integrable (fun t => |s2 t| * w t) :=
    hs2.abs.mul_bdd hwm.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hw t)
  refine ⟨hint, ?_⟩
  calc ∫ t, |s2 t| * w t ≤ ∫ t, K0 * |s2 t| :=
        integral_mono hint (hs2.abs.const_mul K0) (fun t => by
          rw [mul_comm K0]; exact mul_le_mul_of_nonneg_left (hw t) (abs_nonneg _))
    _ = K0 * ∫ t, |s2 t| := integral_const_mul _ _
    _ ≤ K0 * Ω := mul_le_mul_of_nonneg_left hΩ hK

/-- The covariance identity and bound, for a generic positive weight `w`. -/
lemma cov_generic {w s1 s2 : ℝ → ℝ} {θ L2 : ℝ} (hwc : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hwi : Integrable w) (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|)
    (hs2w : Integrable (fun t => s2 t * w t)) (hdw : Integrable (fun t => |t - θ| * w t)) :
    |(∫ t in Iic θ, (s1 t + s2 t) * w t) * (∫ t, w t) -
        (∫ t in Iic θ, w t) * ((∫ t in Iic θ, (s1 t + s2 t) * w t) +
          ∫ t in Ioi θ, (s1 t + s2 t) * w t)| ≤
      (∫ t, w t) * (L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t) := by
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hs1c : Continuous s1 := by
    refine Metric.continuous_iff.2 fun t ε hε => ⟨ε / (L2 + 1), by positivity, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    calc |s1 t' - s1 t| ≤ L2 * |t' - t| := hs1 t' t
      _ ≤ (L2 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
      _ < (L2 + 1) * (ε / (L2 + 1)) := by gcongr
      _ = ε := by field_simp
  -- integrable pieces
  have hd1 : Integrable (fun t => (s1 t - s1 θ) * w t) := by
    refine Integrable.mono' (hdw.const_mul L2) ((hs1c.sub continuous_const).mul hwc).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
  have hs2a : Integrable (fun t => |s2 t| * w t) := by
    have := hs2w.abs
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [abs_mul, abs_of_nonneg (hw0 t)]
  have hsplit : ∀ s : Set ℝ, ∫ t in s, (s1 t + s2 t) * w t =
      s1 θ * (∫ t in s, w t) + (∫ t in s, (s1 t - s1 θ) * w t) + ∫ t in s, s2 t * w t := by
    intro s
    have h : ∀ t, (s1 t + s2 t) * w t = (s1 θ * w t + (s1 t - s1 θ) * w t) + s2 t * w t :=
      fun t => by ring
    simp_rw [h]
    have i1 : IntegrableOn (fun t => s1 θ * w t) s := (hwi.const_mul _).integrableOn
    have i2 : IntegrableOn (fun t => (s1 t - s1 θ) * w t) s := hd1.integrableOn
    have i3 : IntegrableOn (fun t => s2 t * w t) s := hs2w.integrableOn
    have i12 : IntegrableOn (fun t => s1 θ * w t + (s1 t - s1 θ) * w t) s := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul]
  set N := ∫ t in Iic θ, w t
  set U := ∫ t in Ioi θ, w t
  have hZ : ∫ t, w t = N + U := (intervalIntegral.integral_Iic_add_Ioi hwi.integrableOn hwi.integrableOn).symm
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_Iic fun t _ => hw0 t
  have hU0 : 0 ≤ U := setIntegral_nonneg measurableSet_Ioi fun t _ => hw0 t
  set A1 := ∫ t in Iic θ, (s1 t - s1 θ) * w t
  set B1 := ∫ t in Ioi θ, (s1 t - s1 θ) * w t
  set A2 := ∫ t in Iic θ, s2 t * w t
  set B2 := ∫ t in Ioi θ, s2 t * w t
  rw [hsplit, hsplit, hZ]
  have hkey : (s1 θ * N + A1 + A2) * (N + U) - N * (s1 θ * N + A1 + A2 + (s1 θ * U + B1 + B2)) =
      (A1 + A2) * U - N * (B1 + B2) := by ring
  rw [hkey]
  -- bounds on the pieces
  have bnd1 : ∀ s : Set ℝ, MeasurableSet s →
      |∫ t in s, (s1 t - s1 θ) * w t| ≤ L2 * ∫ t in s, |t - θ| * w t := by
    intro s hs
    calc |∫ t in s, (s1 t - s1 θ) * w t| ≤ ∫ t in s, |(s1 t - s1 θ) * w t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in s, L2 * (|t - θ| * w t) := by
          refine setIntegral_mono_on hd1.abs.integrableOn (hdw.const_mul L2).integrableOn hs
            (fun t _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw0 t), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hs1 t θ) (hw0 t)
      _ = L2 * ∫ t in s, |t - θ| * w t := integral_const_mul _ _
  have bnd2 : ∀ s : Set ℝ, |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t| * w t := by
    intro s
    calc |∫ t in s, s2 t * w t| ≤ ∫ t in s, |s2 t * w t| := abs_integral_le_integral_abs
      _ = ∫ t in s, |s2 t| * w t := by
          congr 1; funext t; rw [abs_mul, abs_of_nonneg (hw0 t)]
  have hD := intervalIntegral.integral_Iic_add_Ioi (b := θ) hdw.integrableOn hdw.integrableOn
  have hS2 := intervalIntegral.integral_Iic_add_Ioi (b := θ) hs2a.integrableOn hs2a.integrableOn
  have hA1 := bnd1 (Iic θ) measurableSet_Iic
  have hB1 := bnd1 (Ioi θ) measurableSet_Ioi
  have hA2 := bnd2 (Iic θ)
  have hB2 := bnd2 (Ioi θ)
  have hpos1 : 0 ≤ ∫ t in Iic θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos2 : 0 ≤ ∫ t in Ioi θ, |t - θ| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos3 : 0 ≤ ∫ t in Iic θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have hpos4 : 0 ≤ ∫ t in Ioi θ, |s2 t| * w t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (abs_nonneg _) (hw0 t)
  have e1 : |(A1 + A2) * U - N * (B1 + B2)| ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
    calc |(A1 + A2) * U - N * (B1 + B2)| ≤ |(A1 + A2) * U| + |N * (B1 + B2)| := abs_sub _ _
      _ = |A1 + A2| * U + N * |B1 + B2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hU0, abs_of_nonneg hN0]
      _ ≤ (|A1| + |A2|) * U + N * (|B1| + |B2|) := by
          gcongr <;> exact abs_add_le _ _
  have e2 : (|A1| + |A2|) * U + N * (|B1| + |B2|) ≤ (N + U) * (|A1| + |A2| + |B1| + |B2|) := by
    nlinarith [abs_nonneg A1, abs_nonneg A2, abs_nonneg B1, abs_nonneg B2]
  refine e1.trans (e2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc |A1| + |A2| + |B1| + |B2| ≤
      L2 * ((∫ t in Iic θ, |t - θ| * w t) + ∫ t in Ioi θ, |t - θ| * w t) +
        ((∫ t in Iic θ, |s2 t| * w t) + ∫ t in Ioi θ, |s2 t| * w t) := by nlinarith
    _ = L2 * (∫ t, |t - θ| * w t) + ∫ t, |s2 t| * w t := by rw [hD, hS2]

end bounds

section neg

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

set_option maxHeartbeats 1000000 in
include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- **Strict decrease of the Laplacian belief** at a cutoff quantile `e0` where the prior score
is Lipschitz up to a part of small mass. -/
theorem belief_deriv_neg (e0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) < c1) :
    (-(ς * p (Qc q e0) * q e0) * ZZ p q ς (yy q ς e0) +
        (q e0 + ς) * (AA p' q ς (yy q ς e0) (Qc q e0) * ZZ p q ς (yy q ς e0) -
          NN p q ς (yy q ς e0) (Qc q e0) *
            (AA p' q ς (yy q ς e0) (Qc q e0) + BB p' q ς (yy q ς e0) (Qc q e0)))) /
        ZZ p q ς (yy q ς e0) ^ 2 < 0 := by
  have hqc := q_cont hqd
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hqn : ∀ e, 0 ≤ q e := fun e => (q_pos hc1 hlo e).le
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hL2 : 0 ≤ L2 := by
    have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
  have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
  -- ratio bound
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp hg0 hs2i.abs hΩ hb
  have hxθ : |yy q ς e0 - Qc q e0| / ς = |e0| := by
    rw [← abs_of_pos hς, ← abs_div, abs_of_pos hς, yy_sub hς e0]
  set x := yy q ς e0
  set θ := Qc q e0
  set w : ℝ → ℝ := fun t => p t * q ((x - t) / ς) with hw
  have hwc : Continuous w := hpc.mul (hqc.comp ((continuous_const.sub continuous_id).div_const _))
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hp t).le (hqn _)
  have hwi : Integrable w := pq_int hpi hqc hc1 hlo hhi x
  set K0 := p θ * c2 * exp (Ω + |x - θ| / ς) with hK0
  have hK0pos : 0 < K0 := mul_pos (mul_pos (hp θ) hc2) (exp_pos _)
  set a := 1 / ς - S with ha
  have ha_ge : 3 / (4 * ς) ≤ a := by
    rw [ha]
    have : S ≤ 1 / (4 * ς) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : 1 / ς - 1 / (4 * ς) = 3 / (4 * ς) := by field_simp; ring
    linarith
  have hapos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hwle : ∀ t, w t ≤ K0 * exp (-(a * |t - θ|)) := fun t =>
    w_le hp hhi hrat hς hc2.le hqn x θ t
  have hwK : ∀ t, w t ≤ K0 := fun t =>
    (hwle t).trans (mul_le_of_le_one_right hK0pos.le (exp_le_one_iff.2 (by
      have := mul_nonneg hapos.le (abs_nonneg (t - θ)); linarith)))
  obtain ⟨hdw, hD1⟩ := int_absw hapos hK0pos.le hwc hw0 hwle
  obtain ⟨hs2a, hD2⟩ := int_s2w hwc hw0 hwK hs2i hΩ
  have hs2w : Integrable (fun t => s2 t * w t) :=
    hs2i.mul_bdd hwc.aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 t)]; exact hwK t)
  have hcov := cov_generic hwc hw0 hwi hs1 hs2w hdw
  -- identify the pieces
  have hAA : AA p' q ς x θ = ∫ t in Iic θ, (s1 t + s2 t) * w t := by
    unfold AA; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hBB : BB p' q ς x θ = ∫ t in Ioi θ, (s1 t + s2 t) * w t := by
    unfold BB; congr 1; funext t; rw [hp']; simp only [hw]; ring
  have hNN : NN p q ς x θ = ∫ t in Iic θ, w t := rfl
  have hZZ : ZZ p q ς x = ∫ t, w t := rfl
  rw [hNN, hZZ]
  rw [← hAA, ← hBB] at hcov
  set Z := ∫ t, w t
  set X := AA p' q ς x θ * Z - (∫ t in Iic θ, w t) * (AA p' q ς x θ + BB p' q ς x θ)
  have hZpos : 0 < Z := by
    refine (integral_pos_iff_support_of_nonneg hw0 hwi).2 ?_
    have : Function.support w = univ := by
      ext t
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (hp t) (q_pos hc1 hlo _)).ne'
    rw [this]; simp
  -- bound on X
  have h8 : 8 * K0 / a ^ 2 ≤ K0 * (15 * ς ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have : (3 / (4 * ς)) ^ 2 ≤ a ^ 2 := by gcongr
    have e : (3 / (4 * ς)) ^ 2 * ς ^ 2 = 9 / 16 := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ K0 * 15 * ς ^ 2)]
  have hXb : |X| ≤ Z * (K0 * (15 * L2 * ς ^ 2 + Ω)) := by
    refine hcov.trans (mul_le_mul_of_nonneg_left ?_ hZpos.le)
    have := mul_le_mul_of_nonneg_left (hD1.trans h8) hL2
    nlinarith
  -- conclude
  rw [div_neg_iff]; right
  refine ⟨?_, by positivity⟩
  have hqe : c1 * exp (-|e0|) ≤ q e0 := hlo e0
  have hqe2 : q e0 ≤ c2 := q_le hc1 hlo hhi e0
  have hX : (q e0 + ς) * X ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
    calc (q e0 + ς) * X ≤ (q e0 + ς) * |X| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [hqn e0])
      _ ≤ (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by
          apply mul_le_mul (by linarith) hXb (abs_nonneg _) (by linarith)
  -- key numeric inequality
  have hK0e : K0 = p θ * c2 * exp (Ω + |e0|) := by rw [hK0, hxθ]
  have hkey : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) < ς * p θ * (c1 * exp (-|e0|)) := by
    rw [hK0e]
    have hpθ := hp θ
    have h1 := mul_lt_mul_of_pos_right hcond (by positivity : 0 < ς * p θ * exp (-|e0|))
    have e1 : exp (Ω + 2 * |e0|) * exp (-|e0|) = exp (Ω + |e0|) := by
      rw [← exp_add]; ring_nf
    have e2 : (c2 + ς) * c2 * exp (Ω + 2 * |e0|) * (15 * L2 * ς + Ω / ς) *
        (ς * p θ * exp (-|e0|)) =
        (c2 + ς) * (p θ * c2 * (exp (Ω + 2 * |e0|) * exp (-|e0|)) * (15 * L2 * ς ^ 2 + Ω)) := by
      field_simp
    rw [e2, e1] at h1
    linarith
  have hpq : ς * p θ * (c1 * exp (-|e0|)) * Z ≤ ς * p θ * q e0 * Z := by
    apply mul_le_mul_of_nonneg_right _ hZpos.le
    exact mul_le_mul_of_nonneg_left hqe (mul_nonneg hς.le (hp θ).le)
  have h3 := mul_lt_mul_of_pos_right hkey hZpos
  have e3 : (c2 + ς) * (K0 * (15 * L2 * ς ^ 2 + Ω)) * Z =
      (c2 + ς) * (Z * (K0 * (15 * L2 * ς ^ 2 + Ω))) := by ring
  rw [e3] at h3
  have e4 : -(ς * p θ * q e0) * Z = -(ς * p θ * q e0 * Z) := by ring
  rw [e4]
  linarith

include hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς in
/-- The Laplacian belief is strictly decreasing on `[-E0, E0]`. -/
theorem belief_strictAnti (E0 : ℝ)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1) :
    StrictAntiOn (fun e => NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e)) (Icc (-E0) E0) := by
  have hg0 : ∀ t, 0 ≤ |s2 t| := fun t => abs_nonneg _
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hd := fun e => hasDerivAt_belief hpi hp hpd hpP hg0 hs2i.abs hb hqd hq'b hς hc1 hlo hhi hqi e
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact fun e _ => (hd e).continuousAt.continuousWithinAt
  · intro e he
    rw [interior_Icc] at he
    rw [(hd e).deriv]
    refine belief_deriv_neg hpi hp hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi hSς e
      (lt_of_le_of_lt ?_ hcond)
    have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
    have hL2 : 0 ≤ L2 := by
      have := hs1 1 0; norm_num at this; linarith [abs_nonneg (s1 1 - s1 0)]
    have hΩ0 : 0 ≤ Ω := (integral_nonneg fun t => abs_nonneg (s2 t)).trans hΩ
    have hle : |e| ≤ E0 := abs_le.2 ⟨he.1.le, he.2.le⟩
    gcongr

end neg

end

end ReputationExit.QS


/-!
# QS3: crude dominance of the Laplacian belief outside a window, and single crossing in `e`.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

section dom

variable {p p' s1 s2 q q' : ℝ → ℝ} {Q' ς c1 c2 S P L2 Ω : ℝ}

variable (hpi : Integrable p) (hp : ∀ t, 0 < p t) (hpd : ∀ t, HasDerivAt p (p' t) t)
  (hpP : ∀ t, p t ≤ P) (hp' : ∀ t, p' t = p t * (s1 t + s2 t))
  (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
  (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
  (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q') (hς : 0 < ς)
  (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hqi : Integrable q) (hSς : S * ς ≤ 1 / 4)

/-- The constant of the crude dominance bound. -/
def K1 (c1 c2 Ω : ℝ) : ℝ := 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4)

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
lemma ZZ_lower (x θ : ℝ) :
    2 * ς * c1 * (p θ * exp (-(S * |x - θ| + Ω))) / (c2 / c1 * exp (5 / 4 + Ω)) ≤ ZZ p q ς x := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  have hsup := sup_le_ZZ hp hpi hqc hc1 hlo hhi hrat hς hS0 hSς x x
  simp only [sub_self, zero_div] at hsup
  have hq0 : c1 ≤ q 0 := by have := hlo 0; simpa using this
  have hpx : p θ * exp (-(S * |x - θ| + Ω)) ≤ p x := by
    have h := hrat θ x
    rw [abs_sub_comm] at h
    calc p θ * exp (-(S * |x - θ| + Ω)) ≤ p x * exp (S * |x - θ| + Ω) * exp (-(S * |x - θ| + Ω)) :=
          mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = p x := by rw [mul_assoc, ← exp_add]; simp
  have hK : 0 < c2 / c1 * exp (5 / 4 + Ω) := by positivity
  rw [div_le_iff₀ hK]
  have h1 : c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ p x * q 0 := by
    have := (hp x).le
    calc c1 * (p θ * exp (-(S * |x - θ| + Ω))) ≤ q 0 * p x :=
          mul_le_mul hq0 hpx (by have := hp θ; positivity) (by linarith)
      _ = p x * q 0 := by ring
  have h2 := mul_le_mul_of_nonneg_left (h1.trans hsup) (by positivity : (0:ℝ) ≤ 2 * ς)
  have e : 2 * ς * (c2 / c1 * exp (5 / 4 + Ω) / (2 * ς) * ZZ p q ς x) =
      ZZ p q ς x * (c2 / c1 * exp (5 / 4 + Ω)) := by field_simp
  rw [e] at h2
  linarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≤ 0` the belief is close to one. -/
lemma belief_lower (e : ℝ) (he : e ≤ 0) :
    1 - K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤
      NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : x ≤ θ := by nlinarith
  have hU := UU_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hsplit : NN p q ς x θ + UU p q ς x θ = ZZ p q ς x :=
    intervalIntegral.integral_Iic_add_Ioi (pq_int hpi hqc hc1 hlo hhi x).integrableOn
      (pq_int hpi hqc hc1 hlo hhi x).integrableOn
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = -e := abs_of_nonpos he
  have h1 : (θ - x) / ς = |e| := by rw [he']; field_simp; linarith
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [h1] at hU
  rw [h2] at hZ
  -- U / Z ≤ K1 e^{-3|e|/4}
  have hUZ : UU p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hU.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    have hc1' := hc1
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [le_div_iff₀ hZpos]
  nlinarith

include hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς in
/-- For `e ≥ 0` the belief is close to zero. -/
lemma belief_upper (e : ℝ) (he : 0 ≤ e) :
    NN p q ς (yy q ς e) (Qc q e) / ZZ p q ς (yy q ς e) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) := by
  have hqc := q_cont hqd
  have hc2 : 0 < c2 := c2_pos hc1 hlo hhi
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hp t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hp t).le
  have hrat : ∀ t θ, p t ≤ p θ * exp (S * |t - θ| + Ω) :=
    ratio_le hpd hp (fun t => abs_nonneg _) hs2i.abs hΩ hb
  set x := yy q ς e
  set θ := Qc q e
  have hxθ : (x - θ) / ς = e := yy_sub hς e
  have hxθ' : x - θ = ς * e := by field_simp at hxθ; linarith
  have hle : θ ≤ x := by nlinarith
  have hN := NN_le hp hpi hqc hc1 hlo hhi hrat hς hSς hle
  have hZ := ZZ_lower hpi hp hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς x θ
  have hpθ := hp θ
  have hZpos : 0 < ZZ p q ς x := lt_of_lt_of_le (by positivity) hZ
  have he' : |e| = e := abs_of_nonneg he
  have h2 : |x - θ| = ς * |e| := by rw [hxθ', abs_mul, abs_of_pos hς]
  rw [hxθ, ← he'] at hN
  rw [h2] at hZ
  have hNZ : NN p q ς x θ ≤ K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) * ZZ p q ς x := by
    refine hN.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by unfold K1; positivity))
    unfold K1
    have hSe : S * (ς * |e|) ≤ 1 / 4 * |e| := by
      have := mul_le_mul_of_nonneg_right hSς (abs_nonneg e); nlinarith
    have hexp : exp (-|e|) ≤ exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω := by
      rw [← exp_add, ← exp_add]; apply exp_le_exp.2; linarith
    rw [show 2 / 3 * (c2 / c1) ^ 2 * exp (3 * Ω + 5 / 4) * exp (-(3 / 4 * |e|)) *
        (2 * ς * c1 * (p θ * exp (-(S * (ς * |e|) + Ω))) / (c2 / c1 * exp (5 / 4 + Ω))) =
        4 / 3 * ς * (p θ * exp Ω * c2 * (exp (-(3 / 4 * |e|)) * exp (-(S * (ς * |e|) + Ω)) * exp Ω))
        by
          have h3 : exp (3 * Ω + 5 / 4) = exp Ω * exp Ω * exp (5 / 4 + Ω) := by
            rw [← exp_add, ← exp_add]; ring_nf
          rw [h3]; field_simp; norm_num]
    gcongr
  rw [div_le_iff₀ hZpos]
  linarith

/-- Single crossing in `e` from strict decrease on a window and dominance outside it. -/
lemma crossing_e {H : ℝ → ℝ} {E0 ℓ : ℝ} (hE0 : 0 ≤ E0) (hc : Continuous H)
    (hanti : StrictAntiOn H (Icc (-E0) E0)) (hL : ∀ e ≤ -E0, ℓ < H e) (hR : ∀ e, E0 ≤ e → H e < ℓ) :
    ∃ es, (∀ e < es, ℓ < H e) ∧ (∀ e, es < e → H e < ℓ) := by
  have h1 := hL (-E0) le_rfl
  have h2 := hR E0 le_rfl
  obtain ⟨es, hes, hHe⟩ := intermediate_value_Icc' (show -E0 ≤ E0 by linarith) hc.continuousOn
    ⟨h2.le, h1.le⟩
  refine ⟨es, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : e ≤ -E0
    · exact hL e h
    · push_neg at h
      have := hanti ⟨h.le, by linarith [hes.2]⟩ hes he
      linarith
  · by_cases h : E0 ≤ e
    · exact hR e h
    · push_neg at h
      have := hanti hes ⟨by linarith [hes.1], h.le⟩ he
      linarith

end dom

end

end ReputationExit.QS


/-!
# QS4: quantitative single crossing of the cutoff gain in the regime game.
-/

namespace ReputationExit.QS

open MeasureTheory Set Filter Topology Real ReputationExit.FX

noncomputable section

lemma attack_cutoff' (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

lemma Qc_mono {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) : Monotone (Qc q) := by
  intro a b hab
  have h := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := q) (a := a) (b := b)
    hqi.integrableOn hqi.integrableOn
  have : 0 ≤ ∫ u in a..b, q u := intervalIntegral.integral_nonneg hab (fun u _ => hq0 u)
  unfold Qc; linarith

lemma Qc_le {q : ℝ → ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (e : ℝ) :
    Qc q e ≤ 1 := by
  rw [← hq1]; exact setIntegral_le_integral hqi (Eventually.of_forall hq0)

lemma Qc_nonneg' {q : ℝ → ℝ} (hq0 : ∀ e, 0 ≤ q e) (e : ℝ) : 0 ≤ Qc q e :=
  setIntegral_nonneg measurableSet_Iic fun u _ => hq0 u

lemma yy_strictMono {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e) :
    StrictMono (yy q ς) := by
  intro a b hab
  unfold yy
  have := Qc_mono hqi hq0 hab.le
  nlinarith

lemma yy_surj {q : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς) (hqc : Continuous q) (hqi : Integrable q)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∫ e, q e = 1) (y : ℝ) : ∃ e, yy q ς e = y := by
  have hc : Continuous (yy q ς) :=
    continuous_iff_continuousAt.2 fun e => (yy_hasDerivAt (ς := ς) hqc hqi e).continuousAt
  have h1 : yy q ς ((y - 1) / ς) ≤ y := by
    unfold yy; have := Qc_le hqi hq0 hq1 ((y - 1) / ς); field_simp; linarith
  have h2 : y ≤ yy q ς (y / ς) := by
    unfold yy; have := Qc_nonneg' hq0 (y / ς); field_simp; linarith
  have hle : (y - 1) / ς ≤ y / ς := div_le_div_of_nonneg_right (by linarith) hς.le
  obtain ⟨e, -, he⟩ := intermediate_value_Icc hle hc.continuousOn ⟨h1, h2⟩
  exact ⟨e, he⟩

/-- The regime-change threshold of the cutoff `y(e)` is `Q(e)`. -/
lemma theta_yy (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqi : Integrable G.q)
    (hq0 : ∀ e, 0 ≤ G.q e) (θh : ℝ → ℝ)
    (hθh : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x) (e : ℝ) :
    θh (yy G.q ς e) = Qc G.q e := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h := (hθh (yy G.q ς e) (θh (yy G.q ς e))).2 le_rfl
    rw [attack_cutoff' G hς] at h
    have hyy : yy G.q ς e = Qc G.q e + ς * e := rfl
    have : (yy G.q ς e - θh (yy G.q ς e)) / ς ≤ e := by
      rw [div_le_iff₀ hς]; linarith
    have := Qc_mono hqi hq0 this
    linarith
  · refine (hθh (yy G.q ς e) (Qc G.q e)).1 ?_
    rw [attack_cutoff' G hς, yy_sub hς]

lemma cdf_eq' (G : RegimeGame) (ς x θ : ℝ) :
    G.condCdfTheta ς x θ = NN G.p G.q ς x θ / ZZ G.p G.q ς x := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity NN ZZ
  rw [integral_div]
  rfl

section main

variable {p' s1 s2 q' : ℝ → ℝ} {Q' c1 c2 S P L2 Ω : ℝ}

/-- **Quantitative single crossing of the cutoff gain.** -/
theorem single_crossing_quant (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hpd : ∀ t, HasDerivAt G.p (p' t) t) (hpP : ∀ t, G.p t ≤ P)
    (hp' : ∀ t, p' t = G.p t * (s1 t + s2 t))
    (hs1 : ∀ t t', |s1 t - s1 t'| ≤ L2 * |t - t'|) (hs1b : ∀ t, |s1 t| ≤ S)
    (hs2i : Integrable s2) (hΩ : ∫ t, |s2 t| ≤ Ω)
    (hqd : ∀ e, HasDerivAt G.q (q' e) e) (hq'b : ∀ e, |q' e| ≤ Q')
    (hc1 : 0 < c1) (hlo : ∀ e, c1 * exp (-|e|) ≤ G.q e) (hhi : ∀ e, G.q e ≤ c2 * exp (-|e|))
    (hSς : S * ς ≤ 1 / 4) {E0 : ℝ} (hE0 : 0 ≤ E0)
    (hcond : (c2 + ς) * c2 * exp (Ω + 2 * E0) * (15 * L2 * ς + Ω / ς) < c1)
    {c : ℝ} (hc : 0 < c)
    (hlev1 : K1 c1 c2 Ω * exp (-(3 / 4 * E0)) < c / (1 + c))
    (hlev2 : c / (1 + c) < 1 - K1 c1 c2 Ω * exp (-(3 / 4 * E0))) :
    ∃ xs : ℝ, (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by
  obtain ⟨hqc, -, hqpos, hppos, -, -, hqi, hq1, hpi, -⟩ := id hA3
  have hq0 : ∀ e, 0 ≤ G.q e := fun e => (hqpos e).le
  obtain ⟨θh, -, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  obtain ⟨hgform, -⟩ := ReputationExit.gain_cutoff_monotone G hς hA3 θh hθh
  set H : ℝ → ℝ := fun e => NN G.p G.q ς (yy G.q ς e) (Qc G.q e) / ZZ G.p G.q ς (yy G.q ς e)
    with hH
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hs1b 0)
  have hb : ∀ t, |p' t| ≤ (S + |s2 t|) * G.p t := by
    intro t
    rw [hp', abs_mul, abs_of_pos (hppos t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hs1b t])) (hppos t).le
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun e =>
    (hasDerivAt_belief hpi hppos hpd hpP (fun t => abs_nonneg (s2 t)) hs2i.abs hb hqd hq'b hς hc1
      hlo hhi hqi e).continuousAt
  have hanti := belief_strictAnti hpi hppos hpd hpP hp' hs1 hs1b hs2i hΩ hqd hq'b hς hc1 hlo hhi hqi
    hSς E0 hcond
  have hexp : ∀ e, E0 ≤ |e| → K1 c1 c2 Ω * exp (-(3 / 4 * |e|)) ≤ K1 c1 c2 Ω * exp (-(3 / 4 * E0)) := by
    intro e he
    apply mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by unfold K1; positivity)
  have hL : ∀ e ≤ -E0, c / (1 + c) < H e := by
    intro e he
    have h1 := belief_lower hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp only [hH]; linarith
  have hR : ∀ e, E0 ≤ e → H e < c / (1 + c) := by
    intro e he
    have h1 := belief_upper hpi hppos hpd hp' hs1b hs2i hΩ hqd hς hc1 hlo hhi hSς e (by linarith)
    have h2 := hexp e (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp only [hH]; linarith
  obtain ⟨es, hlt, hgt⟩ := crossing_e hE0 hHc hanti hL hR
  have hgain : ∀ e, G.gain ς c (RegimeGame.cutoff (yy G.q ς e)).1 (yy G.q ς e) =
      (1 + c) * (H e - c / (1 + c)) := by
    intro e
    rw [hgform, theta_yy G hς hqi hq0 θh hθh, cdf_eq']
    simp only [hH]; field_simp
  have hmono := yy_strictMono (q := G.q) hς hqi hq0
  refine ⟨yy G.q ς es, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hlt e (hmono.lt_iff_lt.1 hy)
    have : 0 < H e - c / (1 + c) := by linarith
    positivity
  · obtain ⟨e, rfl⟩ := yy_surj hς hqc hqi hq0 hq1 y
    rw [hgain]
    have := hgt e (hmono.lt_iff_lt.1 hy)
    have : H e - c / (1 + c) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by linarith) this

end main

end

end ReputationExit.QS


/-!
# CF1: the signed posterior mass `D(y,θ) = 2 ∫_{t ≤ θ} f q((y-t)/ς) - ∫ f q((y-t)/ς)`.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.QS

noncomputable section

/-- The signed mass. -/
def DD (f q : ℝ → ℝ) (ς y θ : ℝ) : ℝ :=
  2 * (∫ t in Iic θ, f t * q ((y - t) / ς)) - ∫ t, f t * q ((y - t) / ς)

section noise
variable {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς)

include hqc hqi hς in
lemma hasDerivAt_Qcs (y t : ℝ) :
    HasDerivAt (fun t => -(ς * Qc q ((y - t) / ς))) (q ((y - t) / ς)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (y - t) / ς) (-1 / ς) t := by
    have := ((hasDerivAt_id t).const_sub y).div_const ς
    simpa [neg_div] using this
  have h2 := ((Qc_hasDerivAt hqc hqi ((y - t) / ς)).comp t h1).const_mul ς
  have h3 := h2.neg
  refine h3.congr_deriv ?_
  field_simp

include hqc hqi hς in
lemma qs_int (y : ℝ) : Integrable (fun t => q ((y - t) / ς)) := by
  have h1 : Integrable (fun t => q (t / ς)) := hqi.comp_div hς.ne'
  have := h1.comp_sub_left y
  exact this

include hqc hqi hς in
lemma int_qs (y : ℝ) : ∫ t, q ((y - t) / ς) = ς * ∫ e, q e := by
  have h1 : ∫ t, q ((y - t) / ς) = ∫ t, q (t / ς) := integral_sub_left_eq_self (fun t => q (t / ς)) _ y
  rw [h1, Measure.integral_comp_div (fun t => q t) ς, abs_of_pos hς, smul_eq_mul]

include hqc hqi hς in
lemma int_qs_Ioc (y a b : ℝ) (hab : a ≤ b) :
    ∫ t in Ioc a b, q ((y - t) / ς) = ς * (Qc q ((y - a) / ς) - Qc q ((y - b) / ς)) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(ς * Qc q ((y - t) / ς)))
      (fun t _ => hasDerivAt_Qcs hqc hqi hς y t)
      ((qs_int hqc hqi hς y).intervalIntegrable)]
  ring

include hqc hqi hq0 hq1 hς in
lemma int_qs_Iic (y θ : ℝ) :
    ∫ t in Iic θ, q ((y - t) / ς) = ς * (1 - Qc q ((y - θ) / ς)) := by
  have hlim : Tendsto (fun t => -(ς * Qc q ((y - t) / ς))) atBot (𝓝 (-(ς * 1))) := by
    have h1 : Tendsto (fun t : ℝ => (y - t) / ς) atBot atTop :=
      (tendsto_atTop_add_const_left _ y tendsto_neg_atBot_atTop |>.congr
        (fun t => by ring)).atTop_div_const hς
    have h2 : Tendsto (Qc q) atTop (𝓝 1) := by
      have := MeasureTheory.tendsto_setIntegral_of_monotone (μ := volume) (f := q)
        (s := fun x : ℝ => Iic x) (fun _ => measurableSet_Iic)
        (fun a b hab => Iic_subset_Iic.2 hab) hqi.integrableOn
      have hU : (⋃ x : ℝ, Iic x) = univ := by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact ⟨x, le_rfl⟩
      rw [hU, Measure.restrict_univ, hq1] at this
      exact this
    exact ((h2.comp h1).const_mul ς).neg
  have hint := (qs_int hqc hqi hς y).integrableOn (s := Iic θ)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDerivAt_Qcs hqc hqi hς y t) hint hlim]
  ring

end noise

section weight
variable {f q : ℝ → ℝ} {ς Fb : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς) (hfc : Continuous f) (hfb : ∀ t, |f t| ≤ Fb)

include hqc hqi hς hfc hfb in
lemma fq_int (y : ℝ) : Integrable (fun t => f t * q ((y - t) / ς)) :=
  (qs_int hqc hqi hς y).bdd_mul hfc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hfb t)

include hqc hqi hq0 hq1 hς hfc hfb in
/-- The value of `D` up to the oscillation of `f` around `θ`. -/
lemma DD_value (y θ : ℝ) :
    |DD f q ς y θ - f θ * (ς * (1 - 2 * Qc q ((y - θ) / ς)))| ≤
      ∫ t, |f t - f θ| * q ((y - t) / ς) := by
  have hI := fq_int hqc hqi hς hfc hfb y
  have hQ := qs_int hqc hqi hς y
  have hfθ : Integrable (fun t => (f t - f θ) * q ((y - t) / ς)) :=
    hI.sub (hQ.const_mul (f θ)) |>.congr (Eventually.of_forall fun t => by simp only [Pi.sub_apply]; ring)
  have e1 : ∫ t in Iic θ, f t * q ((y - t) / ς) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * (1 - Qc q ((y - θ) / ς))) := by
    rw [← int_qs_Iic hqc hqi hq0 hq1 hς y θ, ← integral_const_mul, ← integral_add hfθ.integrableOn
      (hQ.const_mul _).integrableOn]
    congr 1; funext t; ring
  have e2 : ∫ t, f t * q ((y - t) / ς) =
      (∫ t, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * 1) := by
    rw [← hq1, ← int_qs hqc hqi hς y, ← integral_const_mul, ← integral_add hfθ (hQ.const_mul _)]
    congr 1; funext t; ring
  unfold DD
  rw [e1, e2]
  have hsplit : ∫ t, (f t - f θ) * q ((y - t) / ς) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + ∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi (b := θ) hfθ.integrableOn hfθ.integrableOn).symm
  rw [hsplit]
  have habs : ∀ s : Set ℝ, |∫ t in s, (f t - f θ) * q ((y - t) / ς)| ≤
      ∫ t in s, |f t - f θ| * q ((y - t) / ς) := fun s => by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have hgi : Integrable (fun t => |f t - f θ| * q ((y - t) / ς)) :=
    hfθ.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  have hsplit2 : ∫ t, |f t - f θ| * q ((y - t) / ς) =
      (∫ t in Iic θ, |f t - f θ| * q ((y - t) / ς)) + ∫ t in Ioi θ, |f t - f θ| * q ((y - t) / ς) :=
    (intervalIntegral.integral_Iic_add_Ioi (b := θ) hgi.integrableOn hgi.integrableOn).symm
  rw [hsplit2]
  have h1 := habs (Iic θ)
  have h2 := habs (Ioi θ)
  have : 2 * ((∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + f θ * (ς * (1 - Qc q ((y - θ) / ς)))) -
      ((∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) + (∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς)) +
        f θ * (ς * 1)) - f θ * (ς * (1 - 2 * Qc q ((y - θ) / ς))) =
      (∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)) - ∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς) := by
    ring
  rw [this]
  calc _ ≤ |∫ t in Iic θ, (f t - f θ) * q ((y - t) / ς)| + |∫ t in Ioi θ, (f t - f θ) * q ((y - t) / ς)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

end weight

section lin
variable {q : ℝ → ℝ} {ς y θ : ℝ}

lemma DD_add {f g : ℝ → ℝ} (hf : Integrable (fun t => f t * q ((y - t) / ς)))
    (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    DD (fun t => f t + g t) q ς y θ = DD f q ς y θ + DD g q ς y θ := by
  unfold DD
  have e1 : ∫ t in Iic θ, (f t + g t) * q ((y - t) / ς) =
      (∫ t in Iic θ, f t * q ((y - t) / ς)) + ∫ t in Iic θ, g t * q ((y - t) / ς) := by
    rw [← integral_add hf.integrableOn hg.integrableOn]; congr 1; funext t; ring
  have e2 : ∫ t, (f t + g t) * q ((y - t) / ς) =
      (∫ t, f t * q ((y - t) / ς)) + ∫ t, g t * q ((y - t) / ς) := by
    rw [← integral_add hf hg]; congr 1; funext t; ring
  rw [e1, e2]; ring

lemma DD_const_mul (c : ℝ) (f : ℝ → ℝ) :
    DD (fun t => c * f t) q ς y θ = c * DD f q ς y θ := by
  unfold DD
  simp_rw [mul_assoc, integral_const_mul]; ring

lemma DD_split {g : ℝ → ℝ} (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    DD g q ς y θ =
      (∫ t in Iic θ, g t * q ((y - t) / ς)) - ∫ t in Ioi θ, g t * q ((y - t) / ς) := by
  unfold DD
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := θ) hg.integrableOn hg.integrableOn]; ring

lemma DD_abs_le {g : ℝ → ℝ} (hq0 : ∀ e, 0 ≤ q e)
    (hg : Integrable (fun t => g t * q ((y - t) / ς))) :
    |DD g q ς y θ| ≤ ∫ t, |g t| * q ((y - t) / ς) := by
  rw [DD_split hg]
  have habs : ∀ s : Set ℝ, |∫ t in s, g t * q ((y - t) / ς)| ≤
      ∫ t in s, |g t| * q ((y - t) / ς) := fun s => by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have hgi : Integrable (fun t => |g t| * q ((y - t) / ς)) :=
    hg.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := θ) hgi.integrableOn hgi.integrableOn]
  calc _ ≤ |∫ t in Iic θ, g t * q ((y - t) / ς)| + |∫ t in Ioi θ, g t * q ((y - t) / ς)| :=
        abs_sub _ _
    _ ≤ _ := add_le_add (habs _) (habs _)

lemma DD_left {g : ℝ → ℝ} (hg : Integrable (fun t => g t * q ((y - t) / ς)))
    (hsupp : ∀ t, θ < t → g t = 0) : DD g q ς y θ = ∫ t, g t * q ((y - t) / ς) := by
  rw [DD_split hg]
  have h0 : ∫ t in Ioi θ, g t * q ((y - t) / ς) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht; rw [hsupp t ht, zero_mul]
  rw [h0, sub_zero, ← intervalIntegral.integral_Iic_add_Ioi (b := θ) hg.integrableOn
    hg.integrableOn, h0, add_zero]

end lin

section tails
variable {q : ℝ → ℝ} {ς : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς)

include hqc hqi hq0 hq1 hς in
lemma int_qs_Ioi (y b : ℝ) : ∫ t in Ioi b, q ((y - t) / ς) = ς * Qc q ((y - b) / ς) := by
  have h := intervalIntegral.integral_Iic_add_Ioi (b := b) (qs_int hqc hqi hς y).integrableOn
    (qs_int hqc hqi hς y).integrableOn
  rw [int_qs hqc hqi hς y, int_qs_Iic hqc hqi hq0 hq1 hς y b, hq1] at h
  unfold Qc at *
  linarith

include hqc hqi hq0 hq1 hς in
/-- Integral bound from a pointwise bound `|g| ≤ B0 + B1·1_{t ≤ a} + B1·1_{t > b}`. -/
lemma int_pw_bound {g : ℝ → ℝ} (hgc : Continuous g) (y a b B0 B1 : ℝ) (hB1 : 0 ≤ B1)
    (hg : ∀ t, |g t| ≤ B0 + B1 * (Iic a).indicator 1 t + B1 * (Ioi b).indicator 1 t) :
    ∫ t, |g t| * q ((y - t) / ς) ≤
      B0 * ς + B1 * (ς * (1 - Qc q ((y - a) / ς))) + B1 * (ς * Qc q ((y - b) / ς)) := by
  have hQ := qs_int hqc hqi hς y
  have hA : Integrable (fun t => (Iic a).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Iic
  have hB : Integrable (fun t => (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Ioi
  have hR : Integrable (fun t => B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    ((hQ.const_mul B0).add (hA.const_mul B1)).add (hB.const_mul B1)
  have hle : ∀ t, |g t| * q ((y - t) / ς) ≤ B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t := by
    intro t
    have h1 := mul_le_mul_of_nonneg_right (hg t) (hq0 ((y - t) / ς))
    have e1 : (Iic a).indicator (fun t => q ((y - t) / ς)) t =
        (Iic a).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Iic a
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    have e2 : (Ioi b).indicator (fun t => q ((y - t) / ς)) t =
        (Ioi b).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Ioi b
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    rw [e1, e2]; nlinarith
  have hgi : Integrable (fun t => |g t| * q ((y - t) / ς)) := by
    refine hR.mono' ((hgc.abs.mul (hqc.comp ((continuous_const.sub continuous_id).div_const ς))
      ).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hq0 _))]
    exact hle t
  calc ∫ t, |g t| * q ((y - t) / ς) ≤ ∫ t, (B0 * q ((y - t) / ς) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) := integral_mono hgi hR hle
    _ = _ := by
      rw [integral_add (by exact (hQ.const_mul B0).add (hA.const_mul B1))
          (by exact hB.const_mul B1),
        integral_add (by exact hQ.const_mul B0) (by exact hA.const_mul B1), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_indicator measurableSet_Ioi, int_qs hqc hqi hς y, hq1,
        int_qs_Iic hqc hqi hq0 hq1 hς y a, int_qs_Ioi hqc hqi hq0 hq1 hς y b]
      ring

end tails

section var
variable {f q : ℝ → ℝ} {ς Fb : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hς : 0 < ς) (hfc : Continuous f) (hfb : ∀ t, |f t| ≤ Fb)

include hqc hqi hq0 hς hfc hfb in
/-- Variation of `D` under a joint translation of signal and threshold. -/
lemma DD_var (y Δ θ θ' Fl : ℝ) (hθ' : θ' ≤ θ + Δ) (hFl : ∀ t ∈ Ioc θ' (θ + Δ), |f t| ≤ Fl) :
    |DD f q ς (y + Δ) θ' - DD f q ς y θ| ≤
      3 * (∫ t, |f (t + Δ) - f t| * q ((y - t) / ς)) +
        2 * (Fl * (ς * (Qc q ((y + Δ - θ') / ς) - Qc q ((y - θ) / ς)))) := by
  set F : ℝ → ℝ := fun t => f t * q ((y + Δ - t) / ς) with hF
  have hFi : Integrable F := fq_int hqc hqi hς hfc hfb (y + Δ)
  have hsh : ∀ s, F (s + Δ) = f (s + Δ) * q ((y - s) / ς) := fun s => by
    simp only [hF]; congr 3; ring
  have hfΔc : Continuous (fun t => f (t + Δ)) := hfc.comp (continuous_id.add continuous_const)
  have hGi : Integrable (fun s => f (s + Δ) * q ((y - s) / ς)) :=
    fq_int hqc hqi hς hfΔc (fun t => hfb (t + Δ)) y
  have hHi : Integrable (fun s => f s * q ((y - s) / ς)) := fq_int hqc hqi hς hfc hfb y
  have T1 : ∫ t, F t = ∫ s, f (s + Δ) * q ((y - s) / ς) := by
    rw [← integral_add_right_eq_self F Δ]; simp_rw [hsh]
  have T2 : ∫ t in Iic (θ + Δ), F t = ∫ s in Iic θ, f (s + Δ) * q ((y - s) / ς) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_add_right_eq_self _ Δ]
    congr 1; funext s
    by_cases hs : s ≤ θ
    · rw [indicator_of_mem (show s + Δ ∈ Iic (θ + Δ) from by simp only [mem_Iic]; linarith),
        indicator_of_mem (show s ∈ Iic θ from hs), hsh]
    · rw [indicator_of_notMem (show s + Δ ∉ Iic (θ + Δ) from by simp only [mem_Iic]; linarith),
        indicator_of_notMem (show s ∉ Iic θ from hs)]
  have T3 : ∫ t in Iic θ', F t = (∫ t in Iic (θ + Δ), F t) - ∫ t in Ioc θ' (θ + Δ), F t := by
    rw [← Iic_union_Ioc_eq_Iic hθ', setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hFi.integrableOn hFi.integrableOn]; ring
  have hdi : Integrable (fun s => (f (s + Δ) - f s) * q ((y - s) / ς)) :=
    (hGi.sub hHi).congr (Eventually.of_forall fun s => by simp only [Pi.sub_apply]; ring)
  have hadi : Integrable (fun s => |f (s + Δ) - f s| * q ((y - s) / ς)) :=
    hdi.abs.congr (Eventually.of_forall fun t => by simp only [abs_mul, abs_of_nonneg (hq0 _)])
  have key : DD f q ς (y + Δ) θ' - DD f q ς y θ =
      2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)) -
        (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)) - 2 * ∫ t in Ioc θ' (θ + Δ), F t := by
    have hD : DD f q ς (y + Δ) θ' = 2 * (∫ t in Iic θ', F t) - ∫ t, F t := rfl
    rw [hD, T3, T2, T1]
    have i1 : ∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς) =
        (∫ s in Iic θ, f (s + Δ) * q ((y - s) / ς)) - ∫ s in Iic θ, f s * q ((y - s) / ς) := by
      rw [← integral_sub hGi.integrableOn hHi.integrableOn]; congr 1; funext s; ring
    have i2 : ∫ s, (f (s + Δ) - f s) * q ((y - s) / ς) =
        (∫ s, f (s + Δ) * q ((y - s) / ς)) - ∫ s, f s * q ((y - s) / ς) := by
      rw [← integral_sub hGi hHi]; congr 1; funext s; ring
    rw [i1, i2]; unfold DD; ring
  have b1 : |∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)| ≤
      ∫ s, |f (s + Δ) - f s| * q ((y - s) / ς) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have : ∫ s in Iic θ, |(f (s + Δ) - f s) * q ((y - s) / ς)| =
        ∫ s in Iic θ, |f (s + Δ) - f s| * q ((y - s) / ς) := by
      congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
    rw [this]
    exact setIntegral_le_integral hadi (Eventually.of_forall fun t =>
      mul_nonneg (abs_nonneg _) (hq0 _))
  have b2 : |∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)| ≤
      ∫ s, |f (s + Δ) - f s| * q ((y - s) / ς) := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hq0 _)]
  have b3 : |∫ t in Ioc θ' (θ + Δ), F t| ≤
      Fl * (ς * (Qc q ((y + Δ - θ') / ς) - Qc q ((y - θ) / ς))) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hQ := qs_int hqc hqi hς (y + Δ)
    have := setIntegral_mono_on hFi.abs.integrableOn (hQ.const_mul Fl).integrableOn
      measurableSet_Ioc (fun t ht => by
        simp only [hF, abs_mul, abs_of_nonneg (hq0 _)]
        exact mul_le_mul_of_nonneg_right (hFl t ht) (hq0 _))
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul, int_qs_Ioc hqc hqi hς (y + Δ) θ' (θ + Δ) hθ',
      show (y + Δ - (θ + Δ)) = y - θ by ring]
  rw [key]
  calc _ ≤ |2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς))| +
        |∫ s, (f (s + Δ) - f s) * q ((y - s) / ς)| + |2 * ∫ t in Ioc θ' (θ + Δ), F t| := by
        have := abs_sub (2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)) -
          (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς))) (2 * ∫ t in Ioc θ' (θ + Δ), F t)
        have := abs_sub (2 * (∫ s in Iic θ, (f (s + Δ) - f s) * q ((y - s) / ς)))
          (∫ s, (f (s + Δ) - f s) * q ((y - s) / ς))
        linarith
    _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_two]
        have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 two_pos.le) b2)
          (mul_le_mul_of_nonneg_left b3 two_pos.le)
        linarith

end var

end

end ReputationExit.CF


/-!
# CH1: the chirp noise `q(e) ∝ sech(e) (1 + a sin(K cosh e))`.
-/

namespace ReputationExit.CH

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- Unnormalized chirp density. -/
def qu (a K : ℝ) (e : ℝ) : ℝ := (1 / cosh e) * (1 + a * sin (K * cosh e))

/-- Normalizing constant. -/
def Zc (a K : ℝ) : ℝ := ∫ e, qu a K e

/-- The chirp noise density. -/
def qc (a K : ℝ) (e : ℝ) : ℝ := qu a K e / Zc a K

/-- Its derivative. -/
def qc' (a K : ℝ) (e : ℝ) : ℝ :=
  (-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e)) +
    (1 / cosh e) * (a * (cos (K * cosh e) * (K * sinh e)))) / Zc a K

lemma cosh_ge_half_exp (e : ℝ) : exp |e| / 2 ≤ cosh e := by
  rw [cosh_eq]
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-e)]
  · rw [abs_of_nonpos h]; linarith [exp_pos e]

lemma cosh_le_exp (e : ℝ) : cosh e ≤ exp |e| := by
  rw [cosh_eq]
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; have : exp (-e) ≤ exp e := exp_le_exp.2 (by linarith); linarith
  · rw [abs_of_nonpos h]; have : exp e ≤ exp (-e) := exp_le_exp.2 (by linarith); linarith

lemma sech_le (e : ℝ) : 1 / cosh e ≤ 2 * exp (-|e|) := by
  rw [div_le_iff₀ (cosh_pos e), exp_neg]
  have := cosh_ge_half_exp e
  have h := exp_pos |e|
  field_simp; linarith

lemma sech_ge (e : ℝ) : exp (-|e|) ≤ 1 / cosh e := by
  rw [le_div_iff₀ (cosh_pos e), exp_neg]
  have := cosh_le_exp e
  have h := exp_pos |e|
  rw [inv_mul_le_iff₀ h]; linarith

variable {a K : ℝ}

lemma qu_le (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : qu a K e ≤ (1 + a) * (2 * exp (-|e|)) := by
  unfold qu
  have h1 : 1 + a * sin (K * cosh e) ≤ 1 + a := by
    have := sin_le_one (K * cosh e); nlinarith
  have h0 : 0 ≤ 1 / cosh e := (one_div_pos.2 (cosh_pos e)).le
  calc 1 / cosh e * (1 + a * sin (K * cosh e)) ≤ (2 * exp (-|e|)) * (1 + a) :=
        mul_le_mul (sech_le e) h1 (by nlinarith [neg_one_le_sin (K * cosh e)]) (by positivity)
    _ = (1 + a) * (2 * exp (-|e|)) := by ring

lemma qu_ge (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : (1 - a) * exp (-|e|) ≤ qu a K e := by
  unfold qu
  have h1 : 1 - a ≤ 1 + a * sin (K * cosh e) := by
    have := neg_one_le_sin (K * cosh e); nlinarith
  calc (1 - a) * exp (-|e|) = exp (-|e|) * (1 - a) := by ring
    _ ≤ 1 / cosh e * (1 + a * sin (K * cosh e)) :=
        mul_le_mul (sech_ge e) h1 (by linarith) (one_div_pos.2 (cosh_pos e)).le

lemma qu_cont : Continuous (qu a K) := by
  unfold qu
  exact (continuous_const.div continuous_cosh fun e => (cosh_pos e).ne').mul
    (continuous_const.add (continuous_const.mul (continuous_sin.comp
      (continuous_const.mul continuous_cosh))))

lemma qu_nonneg (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) : 0 ≤ qu a K e :=
  le_trans (mul_nonneg (by linarith) (exp_pos _).le) (qu_ge ha ha1 e)

lemma qu_int (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Integrable (qu a K) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 ((1 + a) * 2)
  refine Integrable.mono' hi qu_cont.aestronglyMeasurable (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qu_nonneg ha ha1 e)]
  have := qu_le (K := K) ha ha1 e
  simp only [sub_zero, one_mul]
  linarith

lemma int_exp_abs : ∫ e, exp (-|e|) = 2 := by
  obtain ⟨-, hv⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 1
  simpa using hv

lemma int_exp_abs_int : Integrable (fun e : ℝ => exp (-|e|)) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 1
  simpa using hi

lemma Zc_ge (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : 2 * (1 - a) ≤ Zc a K := by
  unfold Zc
  have h := integral_mono (int_exp_abs_int.const_mul (1 - a)) (qu_int (K := K) ha ha1)
    (fun e => qu_ge ha ha1 e)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zc_le (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Zc a K ≤ 4 * (1 + a) := by
  unfold Zc
  have h := integral_mono (qu_int (K := K) ha ha1) (int_exp_abs_int.const_mul ((1 + a) * 2))
    (fun e => by have := qu_le (K := K) ha ha1 e; simp only; linarith)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zc_pos (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : 0 < Zc a K := by
  have := Zc_ge (K := K) ha ha1; linarith

lemma qc_lo (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    (1 - a) / (4 * (1 + a)) * exp (-|e|) ≤ qc a K e := by
  unfold qc
  have hZ := Zc_pos (K := K) ha ha1
  rw [le_div_iff₀ hZ]
  have h1 := qu_ge (K := K) ha ha1 e
  have h2 := Zc_le (K := K) ha ha1
  have h3 : (1 - a) / (4 * (1 + a)) * exp (-|e|) * Zc a K ≤
      (1 - a) / (4 * (1 + a)) * exp (-|e|) * (4 * (1 + a)) :=
    mul_le_mul_of_nonneg_left h2 (by apply mul_nonneg; apply div_nonneg <;> linarith; positivity)
  have h4 : (1 - a) / (4 * (1 + a)) * exp (-|e|) * (4 * (1 + a)) = (1 - a) * exp (-|e|) := by
    field_simp
  linarith

lemma qc_hi (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    qc a K e ≤ (1 + a) / (1 - a) * exp (-|e|) := by
  unfold qc
  have hZ := Zc_pos (K := K) ha ha1
  rw [div_le_iff₀ hZ]
  have h1 := qu_le (K := K) ha ha1 e
  have h2 := Zc_ge (K := K) ha ha1
  have h3 : (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) ≤
      (1 + a) / (1 - a) * exp (-|e|) * Zc a K :=
    mul_le_mul_of_nonneg_left h2 (by apply mul_nonneg; apply div_nonneg <;> linarith; positivity)
  have hne : 1 - a ≠ 0 := by linarith
  have h5 : (1 + a) / (1 - a) * (1 - a) = 1 + a := div_mul_cancel₀ _ hne
  have h4 : (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) = (1 + a) * (2 * exp (-|e|)) := by
    calc (1 + a) / (1 - a) * exp (-|e|) * (2 * (1 - a)) =
        (1 + a) / (1 - a) * (1 - a) * (2 * exp (-|e|)) := by ring
      _ = (1 + a) * (2 * exp (-|e|)) := by rw [h5]
  linarith

lemma qc_int (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : Integrable (qc a K) :=
  (qu_int ha ha1).div_const _

lemma qc_one (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) : ∫ e, qc a K e = 1 := by
  unfold qc
  rw [integral_div]
  exact div_self (Zc_pos ha ha1).ne'

lemma qc_symm (e : ℝ) : qc a K (-e) = qc a K e := by
  unfold qc qu; rw [cosh_neg]

lemma qc_hasDerivAt (e : ℝ) : HasDerivAt (qc a K) (qc' a K e) e := by
  unfold qc qc' qu
  have h1 : HasDerivAt (fun e => 1 / cosh e) (-(sinh e / cosh e ^ 2)) e := by
    have := (Real.hasDerivAt_cosh e).inv (cosh_pos e).ne'
    have e1 : (fun e => 1 / cosh e) = cosh⁻¹ := by funext x; simp
    rw [e1, neg_div] at *; exact this
  have h2 : HasDerivAt (fun e => 1 + a * sin (K * cosh e)) (a * (cos (K * cosh e) * (K * sinh e))) e := by
    have h3 : HasDerivAt (fun e => K * cosh e) (K * sinh e) e := (Real.hasDerivAt_cosh e).const_mul K
    have h4 := (h3.sin).const_mul a
    simpa using h4.const_add 1
  exact ((h1.mul h2).div_const (Zc a K)).congr_deriv (by ring)

lemma qc'_cont : Continuous (qc' a K) := by
  unfold qc'
  refine Continuous.div_const ?_ _
  have hc : ∀ e, cosh e ≠ 0 := fun e => (cosh_pos e).ne'
  have hc2 : ∀ e, cosh e ^ 2 ≠ 0 := fun e => pow_ne_zero _ (hc e)
  refine Continuous.add ?_ ?_
  · exact (continuous_sinh.div (continuous_cosh.pow 2) hc2).neg.mul
      (continuous_const.add (continuous_const.mul (continuous_sin.comp
        (continuous_const.mul continuous_cosh))))
  · exact (continuous_const.div continuous_cosh hc).mul (continuous_const.mul
      ((continuous_cos.comp (continuous_const.mul continuous_cosh)).mul
        (continuous_const.mul continuous_sinh)))

lemma qc'_bound (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2) (e : ℝ) :
    |qc' a K e| ≤ (2 + |K|) / (2 * (1 - a)) := by
  unfold qc'
  have hZ := Zc_pos (K := K) ha ha1
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by nlinarith)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + a * sin (K * cosh e)| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sin_le_one (K * cosh e), neg_one_le_sin (K * cosh e)]
  have hB : |1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| ≤ |K| := by
    rw [show 1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e))) =
      a * cos (K * cosh e) * K * (sinh e / cosh e) by field_simp]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha]
    have := abs_cos_le_one (K * cosh e)
    calc a * |cos (K * cosh e)| * |K| * |sinh e / cosh e| ≤ 1 * 1 * |K| * 1 := by
          gcongr; linarith
      _ = |K| := by ring
  calc |-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e)) +
        1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| * (2 * (1 - a))
      ≤ (2 + |K|) * (2 * (1 - a)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + a * sin (K * cosh e))| +
              |1 / cosh e * (a * (cos (K * cosh e) * (K * sinh e)))| := abs_add_le _ _
          _ ≤ 1 * 2 + |K| := by
              rw [abs_mul, abs_neg]; gcongr
          _ = 2 + |K| := by ring
    _ ≤ (2 + |K|) * Zc a K := by
        apply mul_le_mul_of_nonneg_left (Zc_ge ha ha1) (by positivity)

end

end ReputationExit.CH



namespace ReputationExit.PB

open MeasureTheory Set Filter Topology Asymptotics

noncomputable section

/-- A quadratic Taylor bound gives a derivative. -/
lemma hasDerivAt_of_quad {f : ℝ → ℝ} {f' x K : ℝ}
    (h : ∀ y, |f y - f x - f' * (y - x)| ≤ K * (y - x) ^ 2) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun y => f y - f x - (y - x) • f') =O[𝓝 x] (fun y => (y - x) ^ 2) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul, mul_comm (y - x)]
    exact h y
  have h2 : (fun y : ℝ => (y - x) ^ 2) =o[𝓝 x] (fun y => y - x) := by
    have := (isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
      (show Tendsto (fun y : ℝ => y - x) (𝓝 x) (𝓝 0) by
        have := (continuous_id.sub continuous_const).tendsto x (f := fun y : ℝ => y - x)
        simpa using this)
    exact this
  exact h1.trans_isLittleO h2

/-- `ψ(x) = max(x,0)²`, a `C¹` function vanishing on `(-∞,0]`. -/
def psi (x : ℝ) : ℝ := max x 0 ^ 2

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x := sq_nonneg _

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi x = 0 := by
  unfold psi; rw [max_eq_right hx]; ring

lemma psi_of_nonneg {x : ℝ} (hx : 0 ≤ x) : psi x = x ^ 2 := by
  unfold psi; rw [max_eq_left hx]

lemma psi_quad (x y : ℝ) : |psi y - psi x - 2 * max x 0 * (y - x)| ≤ 1 * (y - x) ^ 2 := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [psi_of_nonneg hx, psi_of_nonneg hy, max_eq_left hx]
    have : y ^ 2 - x ^ 2 - 2 * x * (y - x) = (y - x) ^ 2 := by ring
    rw [this, abs_of_nonneg (sq_nonneg _)]; linarith
  · rw [psi_of_nonneg hx, psi_of_nonpos hy, max_eq_left hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonneg hy, max_eq_right hx]
    rw [abs_le]; constructor <;> nlinarith
  · rw [psi_of_nonpos hx, psi_of_nonpos hy, max_eq_right hx]
    simp only [sub_self, mul_zero, zero_mul, abs_zero, one_mul]; exact sq_nonneg _

lemma psi_hasDeriv (x : ℝ) : HasDerivAt psi (2 * max x 0) x :=
  hasDerivAt_of_quad (psi_quad x)

lemma psi_diff : Differentiable ℝ psi := fun x => (psi_hasDeriv x).differentiableAt

lemma psi_cont : Continuous psi := psi_diff.continuous

/-- The bump `φ(v) = max(1-v²,0)²`, supported on `[-1,1]`. -/
def phi (v : ℝ) : ℝ := psi (1 - v ^ 2)

lemma phi_hasDeriv (v : ℝ) : HasDerivAt phi (2 * max (1 - v ^ 2) 0 * (-(2 * v))) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := by
    have := ((hasDerivAt_pow 2 v).const_sub 1)
    simpa using this
  exact (psi_hasDeriv _).comp v h1

lemma phi_diff : Differentiable ℝ phi := fun v => (phi_hasDeriv v).differentiableAt

lemma phi_cont : Continuous phi := phi_diff.continuous

lemma phi_nonneg (v : ℝ) : 0 ≤ phi v := psi_nonneg _

lemma phi_le_one (v : ℝ) : phi v ≤ 1 := by
  unfold phi psi
  have h0 : 0 ≤ max (1 - v ^ 2) 0 := le_max_right _ _
  have h1 : max (1 - v ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg v]) zero_le_one
  nlinarith

lemma phi_zero_of {v : ℝ} (hv : 1 ≤ |v|) : phi v = 0 := by
  unfold phi
  apply psi_of_nonpos
  have : 1 ≤ v ^ 2 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  linarith

lemma phi_ne_zero {v : ℝ} (h : phi v ≠ 0) : |v| < 1 := by
  by_contra h'
  exact h (phi_zero_of (not_lt.1 h'))

lemma phi_ge {v : ℝ} (hv : |v| ≤ 1 / 2) : 9 / 16 ≤ phi v := by
  unfold phi
  have hv2 : v ^ 2 ≤ 1 / 4 := by
    have := sq_abs v
    nlinarith [abs_nonneg v]
  rw [psi_of_nonneg (by linarith)]
  nlinarith

end

end ReputationExit.PB


/-!
# CN1: comb noise `q(e) ∝ sech(e) (1 + g(e))`, with `g = a (P(e) + P(-e))` a comb packet.
-/

namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real
open ReputationExit.CH

noncomputable section

/-! ## Generic perturbed sech noise -/

/-- Unnormalized density. -/
def qu (g : ℝ → ℝ) (e : ℝ) : ℝ := (1 / cosh e) * (1 + g e)

/-- Normalizing constant. -/
def Zn (g : ℝ → ℝ) : ℝ := ∫ e, qu g e

/-- The normalized density. -/
def qn (g : ℝ → ℝ) (e : ℝ) : ℝ := qu g e / Zn g

/-- Its derivative. -/
def qn' (g g' : ℝ → ℝ) (e : ℝ) : ℝ :=
  (-(sinh e / cosh e ^ 2) * (1 + g e) + (1 / cosh e) * g' e) / Zn g

variable {g g' : ℝ → ℝ} {b D : ℝ}

lemma qu_le (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    qu g e ≤ (1 + b) * (2 * exp (-|e|)) := by
  unfold qu
  have h0 : 0 ≤ 1 / cosh e := (one_div_pos.2 (cosh_pos e)).le
  have h1 := hgb e
  have h2 := hg0 e
  calc 1 / cosh e * (1 + g e) ≤ (2 * exp (-|e|)) * (1 + b) :=
        mul_le_mul (sech_le e) (by linarith) (by linarith) (by positivity)
    _ = (1 + b) * (2 * exp (-|e|)) := by ring

lemma qu_ge (hg0 : ∀ e, 0 ≤ g e) (e : ℝ) : exp (-|e|) ≤ qu g e := by
  unfold qu
  have h2 := hg0 e
  calc exp (-|e|) = exp (-|e|) * 1 := by ring
    _ ≤ 1 / cosh e * (1 + g e) :=
        mul_le_mul (sech_ge e) (by linarith) (by linarith) (one_div_pos.2 (cosh_pos e)).le

lemma qu_cont (hgc : Continuous g) : Continuous (qu g) := by
  unfold qu
  exact (continuous_const.div continuous_cosh fun e => (cosh_pos e).ne').mul
    (continuous_const.add hgc)

lemma qu_nonneg (hg0 : ∀ e, 0 ≤ g e) (e : ℝ) : 0 ≤ qu g e :=
  le_trans (exp_pos _).le (qu_ge hg0 e)

lemma qu_int (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Integrable (qu g) := by
  obtain ⟨hi, -⟩ := ReputationExit.QS.two_sided_exp (b := 1) one_pos 0 ((1 + b) * 2)
  refine Integrable.mono' hi (qu_cont hgc).aestronglyMeasurable (Eventually.of_forall fun e => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (qu_nonneg hg0 e)]
  have := qu_le hg0 hgb e
  simp only [sub_zero, one_mul]
  linarith

lemma Zn_ge (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) : 2 ≤ Zn g := by
  unfold Zn
  have h := integral_mono int_exp_abs_int (qu_int hgc hg0 hgb) (fun e => qu_ge hg0 e)
  rw [int_exp_abs] at h
  linarith

lemma Zn_le (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Zn g ≤ 4 * (1 + b) := by
  unfold Zn
  have h := integral_mono (qu_int hgc hg0 hgb) (int_exp_abs_int.const_mul ((1 + b) * 2))
    (fun e => by have := qu_le hg0 hgb e; simp only; linarith)
  rw [integral_const_mul, int_exp_abs] at h
  linarith

lemma Zn_pos (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) : 0 < Zn g := by
  have := Zn_ge hgc hg0 hgb; linarith

lemma qn_lo (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    1 / (4 * (1 + b)) * exp (-|e|) ≤ qn g e := by
  unfold qn
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  rw [le_div_iff₀ hZ]
  have h1 := qu_ge hg0 e
  have h2 := Zn_le hgc hg0 hgb
  have h3 : 1 / (4 * (1 + b)) * exp (-|e|) * Zn g ≤
      1 / (4 * (1 + b)) * exp (-|e|) * (4 * (1 + b)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 / (4 * (1 + b)) * exp (-|e|) * (4 * (1 + b)) = exp (-|e|) := by
    field_simp
  linarith

lemma qn_hi (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) (e : ℝ) :
    qn g e ≤ (1 + b) * exp (-|e|) := by
  unfold qn
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  rw [div_le_iff₀ hZ]
  have h1 := qu_le hg0 hgb e
  have h2 := Zn_ge hgc hg0 hgb
  have h3 : (1 + b) * exp (-|e|) * 2 ≤ (1 + b) * exp (-|e|) * Zn g :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

lemma qn_int (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    Integrable (qn g) :=
  (qu_int hgc hg0 hgb).div_const _

lemma qn_one (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b) :
    ∫ e, qn g e = 1 := by
  unfold qn
  rw [integral_div]
  exact div_self (Zn_pos hgc hg0 hgb).ne'

lemma qn_symm (hgs : ∀ e, g (-e) = g e) (e : ℝ) : qn g (-e) = qn g e := by
  unfold qn qu; rw [cosh_neg, hgs]

lemma qn_hasDerivAt (hgd : ∀ e, HasDerivAt g (g' e) e) (e : ℝ) :
    HasDerivAt (qn g) (qn' g g' e) e := by
  unfold qn qn' qu
  have h1 : HasDerivAt (fun e => 1 / cosh e) (-(sinh e / cosh e ^ 2)) e := by
    have := (Real.hasDerivAt_cosh e).inv (cosh_pos e).ne'
    have e1 : (fun e => 1 / cosh e) = cosh⁻¹ := by funext x; simp
    rw [e1, neg_div] at *; exact this
  have h2 : HasDerivAt (fun e => 1 + g e) (g' e) e := (hgd e).const_add 1
  exact ((h1.mul h2).div_const (Zn g)).congr_deriv (by ring)

lemma qn'_cont (hgc : Continuous g) (hg'c : Continuous g') : Continuous (qn' g g') := by
  unfold qn'
  refine Continuous.div_const ?_ _
  have hc : ∀ e, cosh e ≠ 0 := fun e => (cosh_pos e).ne'
  have hc2 : ∀ e, cosh e ^ 2 ≠ 0 := fun e => pow_ne_zero _ (hc e)
  refine Continuous.add ?_ ?_
  · exact (continuous_sinh.div (continuous_cosh.pow 2) hc2).neg.mul
      (continuous_const.add hgc)
  · exact (continuous_const.div continuous_cosh hc).mul hg'c

lemma qn'_bound (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e) (hgb : ∀ e, g e ≤ b)
    (hg'b : ∀ e, |g' e| ≤ D) (e : ℝ) : |qn' g g' e| ≤ (1 + b + D) / 2 := by
  unfold qn'
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hg'b 0)
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by norm_num)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + g e| ≤ 1 + b := by
    rw [abs_le]; constructor <;> linarith [hg0 e, hgb e]
  have hsech : |1 / cosh e| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.2 hcp), div_le_one hcp]; exact Real.one_le_cosh e
  have hB : |1 / cosh e * g' e| ≤ D := by
    rw [abs_mul]
    calc |1 / cosh e| * |g' e| ≤ 1 * D := mul_le_mul hsech (hg'b e) (abs_nonneg _) zero_le_one
      _ = D := one_mul D
  calc |-(sinh e / cosh e ^ 2) * (1 + g e) + 1 / cosh e * g' e| * 2
      ≤ (1 + b + D) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + g e)| + |1 / cosh e * g' e| := abs_add_le _ _
          _ ≤ 1 * (1 + b) + D := by
              rw [abs_mul, abs_neg]; gcongr
          _ = 1 + b + D := by ring
    _ ≤ (1 + b + D) * Zn g := by
        apply mul_le_mul_of_nonneg_left (Zn_ge hgc hg0 hgb) (by positivity)

/-! ## The comb packet -/

open ReputationExit.PB

/-- Comb profile `B(y) = max(cos 2πy, 0)²`, period 1, with `B(y) B(y + 1/2) = 0`. -/
def Bc (y : ℝ) : ℝ := psi (cos (2 * π * y))

/-- Its derivative. -/
def Bc' (y : ℝ) : ℝ := 2 * max (cos (2 * π * y)) 0 * (-sin (2 * π * y) * (2 * π))

/-- Envelope `env(x) = φ(4(x - 1/2))`, supported in `[1/4, 3/4]`. -/
def env (x : ℝ) : ℝ := phi (4 * (x - 1 / 2))

/-- Its derivative. -/
def env' (x : ℝ) : ℝ :=
  2 * max (1 - (4 * (x - 1 / 2)) ^ 2) 0 * (-(2 * (4 * (x - 1 / 2)))) * 4

/-- The comb packet `P_M(x) = env(x) B(M x)`. -/
def Pk (M x : ℝ) : ℝ := env x * Bc (M * x)

/-- Its derivative. -/
def Pk' (M x : ℝ) : ℝ := env' x * Bc (M * x) + env x * (Bc' (M * x) * M)

lemma Bc_hasDerivAt (y : ℝ) : HasDerivAt Bc (Bc' y) y := by
  unfold Bc Bc'
  have h1 : HasDerivAt (fun y => 2 * π * y) (2 * π) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * π)
  have h2 := (h1.cos)
  exact (psi_hasDeriv _).comp y h2

lemma env_hasDerivAt (x : ℝ) : HasDerivAt env (env' x) x := by
  unfold env env'
  have h1 : HasDerivAt (fun x => 4 * (x - 1 / 2)) (4 * 1) x :=
    ((hasDerivAt_id x).sub_const (1 / 2)).const_mul 4
  rw [mul_one] at h1
  exact (phi_hasDeriv _).comp x h1

lemma Pk_hasDerivAt (M x : ℝ) : HasDerivAt (Pk M) (Pk' M x) x := by
  unfold Pk Pk'
  have h1 : HasDerivAt (fun x => M * x) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  have h2 : HasDerivAt (fun x => Bc (M * x)) (Bc' (M * x) * M) x :=
    (Bc_hasDerivAt (M * x)).comp x h1
  exact (env_hasDerivAt x).mul h2

lemma Bc_nonneg (y : ℝ) : 0 ≤ Bc y := psi_nonneg _

lemma Bc_le_one (y : ℝ) : Bc y ≤ 1 := by
  unfold Bc psi
  have h0 : 0 ≤ max (cos (2 * π * y)) 0 := le_max_right _ _
  have h1 : max (cos (2 * π * y)) 0 ≤ 1 := max_le (cos_le_one _) zero_le_one
  nlinarith

lemma Bc_anti (y : ℝ) : Bc y * Bc (y + 1 / 2) = 0 := by
  unfold Bc
  have : cos (2 * π * (y + 1 / 2)) = -cos (2 * π * y) := by
    rw [show 2 * π * (y + 1 / 2) = 2 * π * y + π by ring, cos_add_pi]
  rw [this]
  rcases le_total (cos (2 * π * y)) 0 with h | h
  · rw [psi_of_nonpos h, zero_mul]
  · rw [psi_of_nonpos (show -cos (2 * π * y) ≤ 0 by linarith), mul_zero]

lemma Bc_periodic (y : ℝ) (m : ℤ) : Bc (y + m) = Bc y := by
  unfold Bc
  rw [show 2 * π * (y + m) = 2 * π * y + m * (2 * π) by ring, cos_add_int_mul_two_pi]

lemma Bc_cont : Continuous Bc := (Bc_hasDerivAt · |>.differentiableAt) |> fun h =>
  (Differentiable.continuous fun y => h y)

lemma Bc'_cont : Continuous Bc' := by
  unfold Bc'
  have hc : Continuous fun y : ℝ => cos (2 * π * y) := continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous fun y : ℝ => sin (2 * π * y) := continuous_sin.comp (continuous_const.mul continuous_id)
  exact (continuous_const.mul (hc.max continuous_const)).mul (hs.neg.mul continuous_const)

lemma Bc'_bound (y : ℝ) : |Bc' y| ≤ 4 * π := by
  unfold Bc'
  have h0 : 0 ≤ max (cos (2 * π * y)) 0 := le_max_right _ _
  have h1 : max (cos (2 * π * y)) 0 ≤ 1 := max_le (cos_le_one _) zero_le_one
  have hs := abs_sin_le_one (2 * π * y)
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg h0, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  calc |(2:ℝ)| * max (cos (2 * π * y)) 0 * (|sin (2 * π * y)| * (2 * π))
      ≤ 2 * 1 * (1 * (2 * π)) := by
        rw [abs_two]; gcongr
    _ = 4 * π := by ring

lemma env_nonneg (x : ℝ) : 0 ≤ env x := phi_nonneg _

lemma env_le_one (x : ℝ) : env x ≤ 1 := phi_le_one _

lemma env_cont : Continuous env := phi_cont.comp (continuous_const.mul (continuous_id.sub continuous_const))

lemma env'_cont : Continuous env' := by
  unfold env'
  have hv : Continuous fun x : ℝ => 4 * (x - 1 / 2) := continuous_const.mul (continuous_id.sub continuous_const)
  exact ((continuous_const.mul ((continuous_const.sub (hv.pow 2)).max continuous_const)).mul
    (continuous_const.mul hv).neg).mul continuous_const

lemma env'_bound (x : ℝ) : |env' x| ≤ 16 := by
  unfold env'
  set v := 4 * (x - 1 / 2)
  rcases le_total (1 - v ^ 2) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]
    have hv : |v| ≤ 1 := by
      have : v ^ 2 ≤ 1 := by linarith
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h1 : 1 - v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg h]
    calc |(2:ℝ)| * (1 - v ^ 2) * (|(2:ℝ)| * |v|) * |(4:ℝ)| ≤ 2 * 1 * (2 * 1) * 4 := by
          simp only [abs_two, show |(4:ℝ)| = 4 by norm_num]; gcongr
      _ = 16 := by norm_num

lemma env_zero_of {x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : env x = 0 := by
  unfold env
  apply phi_zero_of
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma Pk_nonneg (M x : ℝ) : 0 ≤ Pk M x := mul_nonneg (env_nonneg x) (Bc_nonneg _)

lemma Pk_le_one (M x : ℝ) : Pk M x ≤ 1 := by
  unfold Pk
  have := env_nonneg x; have := env_le_one x; have := Bc_nonneg (M * x); have := Bc_le_one (M * x)
  nlinarith

lemma Pk_cont (M : ℝ) : Continuous (Pk M) :=
  env_cont.mul (Bc_cont.comp (continuous_const.mul continuous_id))

lemma Pk'_cont (M : ℝ) : Continuous (Pk' M) := by
  unfold Pk'
  exact (env'_cont.mul (Bc_cont.comp (continuous_const.mul continuous_id))).add
    (env_cont.mul ((Bc'_cont.comp (continuous_const.mul continuous_id)).mul continuous_const))

lemma Pk'_bound (M x : ℝ) : |Pk' M x| ≤ 16 + 4 * π * |M| := by
  unfold Pk'
  have h1 := env'_bound x
  have h2 := Bc_nonneg (M * x); have h3 := Bc_le_one (M * x)
  have h4 := env_nonneg x; have h5 := env_le_one x
  have h6 := Bc'_bound (M * x)
  calc |env' x * Bc (M * x) + env x * (Bc' (M * x) * M)|
      ≤ |env' x * Bc (M * x)| + |env x * (Bc' (M * x) * M)| := abs_add_le _ _
    _ = |env' x| * Bc (M * x) + env x * (|Bc' (M * x)| * |M|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h4]
    _ ≤ 16 * 1 + 1 * (4 * π * |M|) := by
        gcongr
    _ = 16 + 4 * π * |M| := by ring

lemma Pk_zero_of {M x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : Pk M x = 0 := by
  unfold Pk; rw [env_zero_of hx, zero_mul]

/-! ## The comb noise -/

/-- Symmetric comb perturbation `g(e) = a (P_M(e) + P_M(-e))`. -/
def gc (a M : ℝ) (e : ℝ) : ℝ := a * (Pk M e + Pk M (-e))

/-- Its derivative. -/
def gc' (a M : ℝ) (e : ℝ) : ℝ := a * (Pk' M e - Pk' M (-e))

/-- The comb noise density `q(e) = sech(e)(1 + a(P_M(e) + P_M(-e)))/Z`. -/
def qcomb (a M : ℝ) : ℝ → ℝ := qn (gc a M)

/-- Its derivative. -/
def qcomb' (a M : ℝ) : ℝ → ℝ := qn' (gc a M) (gc' a M)

variable {a M : ℝ}

lemma gc_hasDerivAt (e : ℝ) : HasDerivAt (gc a M) (gc' a M e) e := by
  unfold gc gc'
  have h1 := Pk_hasDerivAt M e
  have h2 : HasDerivAt (fun e => Pk M (-e)) (Pk' M (-e) * (-1)) e :=
    (Pk_hasDerivAt M (-e)).comp e (hasDerivAt_neg e)
  exact ((h1.add h2).const_mul a).congr_deriv (by ring)

lemma gc_cont : Continuous (gc a M) := by
  unfold gc; exact continuous_const.mul ((Pk_cont M).add ((Pk_cont M).comp continuous_neg))

lemma gc'_cont : Continuous (gc' a M) := by
  unfold gc'; exact continuous_const.mul ((Pk'_cont M).sub ((Pk'_cont M).comp continuous_neg))

lemma gc_nonneg (ha : 0 ≤ a) (e : ℝ) : 0 ≤ gc a M e :=
  mul_nonneg ha (add_nonneg (Pk_nonneg M e) (Pk_nonneg M (-e)))

lemma gc_le (ha : 0 ≤ a) (e : ℝ) : gc a M e ≤ 2 * a := by
  unfold gc
  have := Pk_le_one M e; have := Pk_le_one M (-e)
  nlinarith

lemma gc_symm (e : ℝ) : gc a M (-e) = gc a M e := by
  unfold gc; rw [neg_neg, add_comm]

lemma gc'_bound (ha : 0 ≤ a) (e : ℝ) : |gc' a M e| ≤ 2 * a * (16 + 4 * π * |M|) := by
  unfold gc'
  rw [abs_mul, abs_of_nonneg ha]
  have h1 := Pk'_bound M e; have h2 := Pk'_bound M (-e)
  have : |Pk' M e - Pk' M (-e)| ≤ 2 * (16 + 4 * π * |M|) := by
    calc _ ≤ |Pk' M e| + |Pk' M (-e)| := abs_sub _ _
      _ ≤ _ := by linarith
  calc a * |Pk' M e - Pk' M (-e)| ≤ a * (2 * (16 + 4 * π * |M|)) := by gcongr
    _ = _ := by ring

lemma qcomb_lo (ha : 0 ≤ a) (e : ℝ) : 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qcomb a M e :=
  qn_lo gc_cont (gc_nonneg ha) (gc_le ha) e

lemma qcomb_hi (ha : 0 ≤ a) (e : ℝ) : qcomb a M e ≤ (1 + 2 * a) * exp (-|e|) :=
  qn_hi gc_cont (gc_nonneg ha) (gc_le ha) e

lemma qcomb_int (ha : 0 ≤ a) : Integrable (qcomb a M) := qn_int gc_cont (gc_nonneg ha) (gc_le ha)

lemma qcomb_one (ha : 0 ≤ a) : ∫ e, qcomb a M e = 1 := qn_one gc_cont (gc_nonneg ha) (gc_le ha)

lemma qcomb_symm (e : ℝ) : qcomb a M (-e) = qcomb a M e := qn_symm gc_symm e

lemma qcomb_hasDerivAt (e : ℝ) : HasDerivAt (qcomb a M) (qcomb' a M e) e :=
  qn_hasDerivAt gc_hasDerivAt e

lemma qcomb'_cont : Continuous (qcomb' a M) := qn'_cont gc_cont gc'_cont

lemma qcomb'_bound (ha : 0 ≤ a) (e : ℝ) :
    |qcomb' a M e| ≤ (1 + 2 * a + 2 * a * (16 + 4 * π * |M|)) / 2 :=
  qn'_bound gc_cont (gc_nonneg ha) (gc_le ha) (gc'_bound ha) e

end

end ReputationExit.CN


namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real

/-- Assumption 3 for the comb noise. -/
theorem a3_comb (a M : ℝ) (ha : 0 ≤ a)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    (⟨cmax, hcmax, kappa, mu, p, qcomb a M⟩ : RegimeGame).Assumption3 ς := by
  have h1a : 0 < 1 + 2 * a := by linarith
  have hc1 : 0 < 1 / (4 * (1 + 2 * a)) := by positivity
  have hρ : (1 + 2 * a) / (1 / (4 * (1 + 2 * a))) = 4 * (1 + 2 * a) ^ 2 := by
    field_simp
  refine ReputationExit.assumption_3_comparable_noise (qcomb a M) (qcomb' a M)
    ((1 + 2 * a + 2 * a * (16 + 4 * π * |M|)) / 2) (1 / (4 * (1 + 2 * a))) (1 + 2 * a)
    qcomb_hasDerivAt qcomb'_cont (qcomb'_bound ha) hc1 (qcomb_lo ha) (qcomb_hi ha) (qcomb_int ha)
    (qcomb_one ha) qcomb_symm cmax hcmax kappa mu p p' g S G0 ς hς hpd hpos hbdd hpi hp1 hsym hmu
    hg hgi hG hb hS ?_ ?_
  · rw [hρ]; convert hSς using 2; ring
  · rw [hρ]; convert hG0 using 2; ring

end ReputationExit.CN


/-!
# CN3: tail comb noise `q(e) ∝ sech(e) (1 + a (F(e) + F(-e)))`, `F = Σ_n env(x-2n) B(K e^{2n} x)`.
-/

namespace ReputationExit.CN

open MeasureTheory Set Filter Topology Real
open ReputationExit.CH ReputationExit.PB

noncomputable section

/-- Generic derivative bound with a `sech`-weighted bound on `g'`. -/
lemma qn'_bound2 {g g' : ℝ → ℝ} {b D : ℝ} (hgc : Continuous g) (hg0 : ∀ e, 0 ≤ g e)
    (hgb : ∀ e, g e ≤ b) (hg'b : ∀ e, |1 / cosh e * g' e| ≤ D) (e : ℝ) :
    |qn' g g' e| ≤ (1 + b + D) / 2 := by
  unfold qn'
  have hZ := Zn_pos hgc hg0 hgb
  have hb : 0 ≤ b := le_trans (hg0 0) (hgb 0)
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (hg'b 0)
  rw [abs_div, abs_of_pos hZ, div_le_div_iff₀ hZ (by norm_num)]
  have hcp := cosh_pos e
  have ht : |sinh e / cosh e| ≤ 1 := by
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    have := cosh_sq e; nlinarith [abs_nonneg (sinh e), sq_abs (sinh e), cosh_pos e]
  have hs1 : |sinh e / cosh e ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hcp 2), div_le_one (pow_pos hcp 2)]
    have h1 : 1 ≤ cosh e := Real.one_le_cosh e
    have : |sinh e| ≤ cosh e := by
      rw [abs_div, abs_of_pos hcp, div_le_one hcp] at ht; exact ht
    nlinarith
  have hA : |1 + g e| ≤ 1 + b := by
    rw [abs_le]; constructor <;> linarith [hg0 e, hgb e]
  calc |-(sinh e / cosh e ^ 2) * (1 + g e) + 1 / cosh e * g' e| * 2
      ≤ (1 + b + D) * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        calc _ ≤ |-(sinh e / cosh e ^ 2) * (1 + g e)| + |1 / cosh e * g' e| := abs_add_le _ _
          _ ≤ 1 * (1 + b) + D := by
              rw [abs_mul, abs_neg]; gcongr; exact hg'b e
          _ = 1 + b + D := by ring
    _ ≤ (1 + b + D) * Zn g := by
        apply mul_le_mul_of_nonneg_left (Zn_ge hgc hg0 hgb) (by positivity)

/-! ## Tail packets -/

/-- Frequency of packet `n`. -/
def Mf (K : ℝ) (n : ℕ) : ℝ := K * exp (2 * n)

/-- Packet `n`: envelope on `(2n + 1/4, 2n + 3/4)`, comb of frequency `K e^{2n}`. -/
def tp (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := Pk (Mf K n) (x - 2 * n)

/-- Its derivative. -/
def tp' (K : ℝ) (n : ℕ) (x : ℝ) : ℝ := Pk' (Mf K n) (x - 2 * n)

/-- Sum of the packets. -/
def FF (K : ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, tp K n x

/-- Its derivative. -/
def FF' (K : ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, tp' K n x

/-- Index of the packet near `x`. -/
def nidx (x : ℝ) : ℕ := ⌊x / 2⌋₊

lemma env'_zero_of {x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : env' x = 0 := by
  unfold env'
  have : 1 - (4 * (x - 1 / 2)) ^ 2 ≤ 0 := by
    simp only [mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [max_eq_right this]; ring

lemma Pk'_zero_of {M x : ℝ} (hx : x ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : Pk' M x = 0 := by
  unfold Pk'; rw [env'_zero_of hx, env_zero_of hx]; ring

lemma off_support {x y : ℝ} (hy : |y - x| < 1 / 4) {n : ℕ} (hn : n ≠ nidx x) :
    y - 2 * n ∉ Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hy' := abs_lt.1 hy
  rcases lt_or_gt_of_ne hn with h | h
  · -- `n < nidx x`
    have hm1 : 1 ≤ nidx x := by omega
    have hx0 : 0 ≤ x / 2 := by
      by_contra hneg
      have : nidx x = 0 := Nat.floor_eq_zero.2 (by linarith)
      omega
    have hle : (nidx x : ℝ) ≤ x / 2 := Nat.floor_le hx0
    have hn1 : (n : ℝ) + 1 ≤ nidx x := by exact_mod_cast h
    intro hmem
    have := hmem.2
    linarith
  · -- `nidx x < n`
    have hlt : x / 2 < (nidx x : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn1 : (nidx x : ℝ) + 1 ≤ n := by exact_mod_cast h
    intro hmem
    have := hmem.1
    linarith

lemma tp_zero {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) {n : ℕ} (hn : n ≠ nidx x) : tp K n y = 0 :=
  Pk_zero_of (off_support hy hn)

lemma tp'_zero {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) {n : ℕ} (hn : n ≠ nidx x) : tp' K n y = 0 :=
  Pk'_zero_of (off_support hy hn)

lemma FF_eq {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) : FF K y = tp K (nidx x) y := by
  unfold FF
  exact tsum_eq_single _ fun n hn => tp_zero hy K hn

lemma FF'_eq {x y : ℝ} (hy : |y - x| < 1 / 4) (K : ℝ) : FF' K y = tp' K (nidx x) y := by
  unfold FF'
  exact tsum_eq_single _ fun n hn => tp'_zero hy K hn

lemma tp_hasDerivAt (K : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (tp K n) (tp' K n x) x := by
  unfold tp tp'
  have h : HasDerivAt (fun x : ℝ => x - 2 * n) 1 x := (hasDerivAt_id x).sub_const _
  have := (Pk_hasDerivAt (Mf K n) (x - 2 * n)).comp x h
  rw [mul_one] at this; exact this

lemma near (x : ℝ) : ∀ᶠ y in 𝓝 x, |y - x| < 1 / 4 := by
  have : Metric.ball x (1 / 4) ∈ 𝓝 x := Metric.ball_mem_nhds x (by norm_num)
  filter_upwards [this] with y hy
  rwa [Metric.mem_ball, Real.dist_eq] at hy

lemma FF_hasDerivAt (K x : ℝ) : HasDerivAt (FF K) (FF' K x) x := by
  have h1 : FF K =ᶠ[𝓝 x] tp K (nidx x) := by
    filter_upwards [near x] with y hy using FF_eq hy K
  rw [FF'_eq (x := x) (by simp) K]
  exact (tp_hasDerivAt K (nidx x) x).congr_of_eventuallyEq h1

lemma FF'_contAt (K x : ℝ) : ContinuousAt (FF' K) x := by
  have h1 : FF' K =ᶠ[𝓝 x] tp' K (nidx x) := by
    filter_upwards [near x] with y hy using FF'_eq hy K
  refine ContinuousAt.congr ?_ h1.symm
  unfold tp'
  exact ((Pk'_cont _).comp (continuous_id.sub continuous_const)).continuousAt

lemma FF'_cont (K : ℝ) : Continuous (FF' K) := continuous_iff_continuousAt.2 (FF'_contAt K)

lemma FF_cont (K : ℝ) : Continuous (FF K) :=
  continuous_iff_continuousAt.2 fun x => (FF_hasDerivAt K x).continuousAt

lemma FF_nonneg (K x : ℝ) : 0 ≤ FF K x := by
  rw [FF_eq (x := x) (by simp) K]; exact Pk_nonneg _ _

lemma FF_le_one (K x : ℝ) : FF K x ≤ 1 := by
  rw [FF_eq (x := x) (by simp) K]; exact Pk_le_one _ _

/-- The weighted derivative bound `sech(x) |F'(x)| ≤ 32 + 8πK`. -/
lemma sech_FF'_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |1 / cosh x * FF' K x| ≤ 32 + 8 * π * K := by
  rw [FF'_eq (x := x) (by simp) K]
  set n := nidx x
  by_cases hs : x - 2 * n ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have hxn : 2 * (n : ℝ) ≤ |x| := by
      rw [abs_of_pos (by linarith [hs.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])]; linarith [hs.1]
    have h1 : 1 / cosh x ≤ 2 * exp (-(2 * n)) :=
      (sech_le x).trans (by gcongr)
    have h2 : |tp' K n x| ≤ 16 + 4 * π * |Mf K n| := Pk'_bound _ _
    have hM : |Mf K n| = K * exp (2 * n) := by
      unfold Mf; rw [abs_of_nonneg (by positivity)]
    rw [hM] at h2
    rw [abs_mul, abs_of_pos (one_div_pos.2 (cosh_pos x))]
    have he : exp (-(2 * (n : ℝ))) * exp (2 * n) = 1 := by rw [← exp_add]; simp
    have he1 : exp (-(2 * (n : ℝ))) ≤ 1 := exp_le_one_iff.2 (by
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    calc 1 / cosh x * |tp' K n x| ≤ 2 * exp (-(2 * n)) * (16 + 4 * π * (K * exp (2 * n))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 32 * exp (-(2 * n)) + 8 * π * K * (exp (-(2 * (n : ℝ))) * exp (2 * n)) := by ring
      _ ≤ 32 + 8 * π * K := by
          rw [he]; nlinarith [pi_pos]
  · unfold tp'; rw [Pk'_zero_of hs]; simp; positivity

/-! ## The tail comb noise -/

/-- `g(e) = a (F(e) + F(-e))`. -/
def gt (a K : ℝ) (e : ℝ) : ℝ := a * (FF K e + FF K (-e))

/-- Its derivative. -/
def gt' (a K : ℝ) (e : ℝ) : ℝ := a * (FF' K e - FF' K (-e))

/-- The tail comb noise density. -/
def qtail (a K : ℝ) : ℝ → ℝ := qn (gt a K)

/-- Its derivative. -/
def qtail' (a K : ℝ) : ℝ → ℝ := qn' (gt a K) (gt' a K)

variable {a K : ℝ}

lemma gt_hasDerivAt (e : ℝ) : HasDerivAt (gt a K) (gt' a K e) e := by
  unfold gt gt'
  have h1 := FF_hasDerivAt K e
  have h2 : HasDerivAt (fun e => FF K (-e)) (FF' K (-e) * (-1)) e :=
    (FF_hasDerivAt K (-e)).comp e (hasDerivAt_neg e)
  exact ((h1.add h2).const_mul a).congr_deriv (by ring)

lemma gt_cont : Continuous (gt a K) := by
  unfold gt; exact continuous_const.mul ((FF_cont K).add ((FF_cont K).comp continuous_neg))

lemma gt'_cont : Continuous (gt' a K) := by
  unfold gt'; exact continuous_const.mul ((FF'_cont K).sub ((FF'_cont K).comp continuous_neg))

lemma gt_nonneg (ha : 0 ≤ a) (e : ℝ) : 0 ≤ gt a K e :=
  mul_nonneg ha (add_nonneg (FF_nonneg K e) (FF_nonneg K (-e)))

lemma gt_le (ha : 0 ≤ a) (e : ℝ) : gt a K e ≤ 2 * a := by
  unfold gt
  have := FF_le_one K e; have := FF_le_one K (-e)
  nlinarith

lemma gt_symm (e : ℝ) : gt a K (-e) = gt a K e := by
  unfold gt; rw [neg_neg, add_comm]

lemma gt'_bound (ha : 0 ≤ a) (hK : 0 ≤ K) (e : ℝ) :
    |1 / cosh e * gt' a K e| ≤ 2 * a * (32 + 8 * π * K) := by
  unfold gt'
  have h1 := sech_FF'_le hK e
  have h2 := sech_FF'_le hK (-e)
  rw [cosh_neg] at h2
  rw [show 1 / cosh e * (a * (FF' K e - FF' K (-e))) =
    a * (1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)) by ring, abs_mul, abs_of_nonneg ha]
  have : |1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)| ≤ 2 * (32 + 8 * π * K) := by
    calc _ ≤ |1 / cosh e * FF' K e| + |1 / cosh e * FF' K (-e)| := abs_sub _ _
      _ ≤ _ := by linarith
  calc a * |1 / cosh e * FF' K e - 1 / cosh e * FF' K (-e)| ≤ a * (2 * (32 + 8 * π * K)) := by
        gcongr
    _ = _ := by ring

lemma qtail_lo (ha : 0 ≤ a) (e : ℝ) : 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qtail a K e :=
  qn_lo gt_cont (gt_nonneg ha) (gt_le ha) e

lemma qtail_hi (ha : 0 ≤ a) (e : ℝ) : qtail a K e ≤ (1 + 2 * a) * exp (-|e|) :=
  qn_hi gt_cont (gt_nonneg ha) (gt_le ha) e

lemma qtail_int (ha : 0 ≤ a) : Integrable (qtail a K) := qn_int gt_cont (gt_nonneg ha) (gt_le ha)

lemma qtail_one (ha : 0 ≤ a) : ∫ e, qtail a K e = 1 := qn_one gt_cont (gt_nonneg ha) (gt_le ha)

lemma qtail_symm (e : ℝ) : qtail a K (-e) = qtail a K e := qn_symm gt_symm e

lemma qtail_hasDerivAt (e : ℝ) : HasDerivAt (qtail a K) (qtail' a K e) e :=
  qn_hasDerivAt gt_hasDerivAt e

lemma qtail'_cont : Continuous (qtail' a K) := qn'_cont gt_cont gt'_cont

lemma qtail'_bound (ha : 0 ≤ a) (hK : 0 ≤ K) (e : ℝ) :
    |qtail' a K e| ≤ (1 + 2 * a + 2 * a * (32 + 8 * π * K)) / 2 :=
  qn'_bound2 gt_cont (gt_nonneg ha) (gt_le ha) (gt'_bound ha hK) e

/-- Assumption 3 for the tail comb noise. -/
theorem a3_tail (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hG0 : G0 ≤ 1 / (768 * (1 + 2 * a) ^ 4)) :
    (⟨cmax, hcmax, kappa, mu, p, qtail a K⟩ : RegimeGame).Assumption3 ς := by
  have h1a : 0 < 1 + 2 * a := by linarith
  have hc1 : 0 < 1 / (4 * (1 + 2 * a)) := by positivity
  have hρ : (1 + 2 * a) / (1 / (4 * (1 + 2 * a))) = 4 * (1 + 2 * a) ^ 2 := by
    field_simp
  refine ReputationExit.assumption_3_comparable_noise (qtail a K) (qtail' a K)
    ((1 + 2 * a + 2 * a * (32 + 8 * π * K)) / 2) (1 / (4 * (1 + 2 * a))) (1 + 2 * a)
    qtail_hasDerivAt qtail'_cont (qtail'_bound ha hK) hc1 (qtail_lo ha) (qtail_hi ha)
    (qtail_int ha) (qtail_one ha) qtail_symm cmax hcmax kappa mu p p' g S G0 ς hς hpd hpos hbdd
    hpi hp1 hsym hmu hg hgi hG hb hS ?_ ?_
  · rw [hρ]; convert hSς using 2; ring
  · rw [hρ]; convert hG0 using 2; ring

end

end ReputationExit.CN


/-!
# PW1: comb wiggles of the prior accumulating at `θs`.

`W θ = Σ_k A ς_k tp K (k+1) ((θs - θ)/ς_k)`: the `k`-th wiggle copies the `(k+1)`-st noise packet
at scale `ς_k`, located at `θs - θ ∈ ς_k (2k+2+1/4, 2k+2+3/4)`.
-/

namespace ReputationExit.CW

open MeasureTheory Set Filter Topology Real Asymptotics
open ReputationExit.CN ReputationExit.PB

noncomputable section

variable (A K θs : ℝ) (ς : ℕ → ℝ)

/-- The `k`-th wiggle. -/
def Wk (k : ℕ) (θ : ℝ) : ℝ := A * ς k * tp K (k + 1) ((θs - θ) / ς k)

/-- Its derivative. -/
def Wk' (k : ℕ) (θ : ℝ) : ℝ := -(A * tp' K (k + 1) ((θs - θ) / ς k))

/-- The wiggle sum. -/
def WW (θ : ℝ) : ℝ := ∑' k, Wk A K θs ς k θ

/-- Its derivative. -/
def WW' (θ : ℝ) : ℝ := ∑' k, Wk' A K θs ς k θ

/-- The dominating function for `|W'|`. -/
def gW (θ : ℝ) : ℝ := ∑' k, |Wk' A K θs ς k θ|

/-- `θ` lies in the active window of wiggle `k`. -/
def Act (k : ℕ) (θ : ℝ) : Prop := ς k * (2 * k + 2) < θs - θ ∧ θs - θ < ς k * (2 * k + 3)

variable {A K θs ς}

section basic

variable (hς : ∀ k, 0 < ς k) (hsep : ∀ k, ς (k + 1) * (2 * k + 5) ≤ ς k)
include hς

lemma act_of_tp {k : ℕ} {θ : ℝ} (h : (θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    Act θs ς k θ := by
  have hk := hς k
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  constructor
  · have : 2 * (k : ℝ) + 2 < (θs - θ) / ς k := by linarith
    rwa [lt_div_iff₀ hk, mul_comm] at this
  · have : (θs - θ) / ς k < 2 * (k : ℝ) + 3 := by linarith
    rwa [div_lt_iff₀ hk, mul_comm] at this

lemma Wk_zero {k : ℕ} {θ : ℝ} (h : ¬ Act θs ς k θ) : Wk A K θs ς k θ = 0 := by
  unfold Wk tp
  rw [Pk_zero_of (fun hm => h (act_of_tp hς hm))]; ring

lemma Wk'_zero {k : ℕ} {θ : ℝ} (h : ¬ Act θs ς k θ) : Wk' A K θs ς k θ = 0 := by
  unfold Wk' tp'
  rw [Pk'_zero_of (fun hm => h (act_of_tp hς hm))]; ring

include hsep

/-- `r_k = ς_k (2k+3)` decreases by a factor `3`. -/
lemma r_succ (k : ℕ) : ς (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 3) ≤ ς k * (2 * k + 3) / 3 := by
  have h := hsep k
  have hk := hς k
  push_cast
  have : ς (k + 1) * (2 * ((k : ℝ) + 1) + 3) = ς (k + 1) * (2 * k + 5) := by ring
  rw [this]
  have : ς k ≤ ς k * (2 * k + 3) / 3 := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  linarith

lemma r_anti {j k : ℕ} (h : j ≤ k) : ς k * (2 * k + 3) ≤ ς j * (2 * j + 3) := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have := r_succ hς hsep m
    have hp : 0 ≤ ς m * (2 * (m : ℝ) + 3) := mul_nonneg (hς m).le (by positivity)
    push_cast at this ⊢
    linarith

lemma r_le (k : ℕ) : ς k * (2 * k + 3) ≤ ς 0 * 3 / 3 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have := r_succ hς hsep n
    rw [pow_succ]
    calc ς (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) + 3) ≤ ς n * (2 * n + 3) / 3 := this
      _ ≤ ς 0 * 3 / 3 ^ n / 3 := by gcongr
      _ = ς 0 * 3 / (3 ^ n * 3) := by ring

/-- Lower end of window `j` dominates the upper end of later windows. -/
lemma low_ge {j k : ℕ} (h : j < k) : ς k * (2 * k + 3) ≤ ς j * (2 * j + 2) := by
  have h1 := r_anti hς hsep (Nat.succ_le_of_lt h)
  have h2 := hsep j
  have hj := hς j
  push_cast at h1
  have : ς (j + 1) * (2 * ((j : ℝ) + 1) + 3) = ς (j + 1) * (2 * j + 5) := by ring
  rw [this] at h1
  have : ς j ≤ ς j * (2 * j + 2) := by
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  linarith

lemma act_unique {j k : ℕ} {θ : ℝ} (hj : Act θs ς j θ) (hk : Act θs ς k θ) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := low_ge hς hsep h; linarith [hj.1, hk.2]
  · have := low_ge hς hsep h; linarith [hj.2, hk.1]

lemma WW_eq {k : ℕ} {θ : ℝ} (hk : Act θs ς k θ) : WW A K θs ς θ = Wk A K θs ς k θ := by
  unfold WW
  exact tsum_eq_single k fun j hj => Wk_zero hς (fun ha => hj (act_unique hς hsep ha hk))

lemma WW_zero {θ : ℝ} (h : ∀ k, ¬ Act θs ς k θ) : WW A K θs ς θ = 0 := by
  unfold WW; simp [Wk_zero hς (h _)]

lemma WW'_eq {k : ℕ} {θ : ℝ} (hk : Act θs ς k θ) : WW' A K θs ς θ = Wk' A K θs ς k θ := by
  unfold WW'
  exact tsum_eq_single k fun j hj => Wk'_zero hς (fun ha => hj (act_unique hς hsep ha hk))

lemma WW'_zero {θ : ℝ} (h : ∀ k, ¬ Act θs ς k θ) : WW' A K θs ς θ = 0 := by
  unfold WW'; simp [Wk'_zero hς (h _)]

omit hsep in
lemma Wk_hasDerivAt (k : ℕ) (θ : ℝ) : HasDerivAt (Wk A K θs ς k) (Wk' A K θs ς k θ) θ := by
  unfold Wk Wk'
  have hk := (hς k).ne'
  have h1 : HasDerivAt (fun θ => (θs - θ) / ς k) (-1 / ς k) θ := by
    have := ((hasDerivAt_id θ).const_sub θs).div_const (ς k)
    simpa [neg_div] using this
  have h2 := ((tp_hasDerivAt K (k + 1) ((θs - θ) / ς k)).comp θ h1).const_mul (A * ς k)
  refine h2.congr_deriv ?_
  field_simp

omit hsep in
lemma Wk_nonneg (hA : 0 ≤ A) (k : ℕ) (θ : ℝ) : 0 ≤ Wk A K θs ς k θ := by
  unfold Wk tp; exact mul_nonneg (mul_nonneg hA (hς k).le) (Pk_nonneg _ _)

omit hsep in
lemma Wk_le (hA : 0 ≤ A) (k : ℕ) (θ : ℝ) : Wk A K θs ς k θ ≤ A * ς k := by
  unfold Wk tp
  have := Pk_le_one (Mf K (k + 1)) ((θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ))
  have h0 : 0 ≤ A * ς k := mul_nonneg hA (hς k).le
  nlinarith

omit hsep in
lemma Wk'_bound (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) (θ : ℝ) :
    |Wk' A K θs ς k θ| ≤ A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) := by
  unfold Wk' tp'
  rw [abs_neg, abs_mul, abs_of_nonneg hA]
  have h := Pk'_bound (Mf K (k + 1)) ((θs - θ) / ς k - 2 * ((k + 1 : ℕ) : ℝ))
  have hM : |Mf K (k + 1)| = K * exp (2 * ((k + 1 : ℕ) : ℝ)) := by
    unfold Mf; rw [abs_of_nonneg (by positivity)]
  rw [hM] at h
  exact mul_le_mul_of_nonneg_left h hA

omit hς hsep in
lemma Wk'_cont (k : ℕ) : Continuous (Wk' A K θs ς k) := by
  unfold Wk' tp'
  exact (continuous_const.mul ((Pk'_cont _).comp
    (((continuous_const.sub continuous_id).div_const _).sub continuous_const))).neg

omit hsep in
lemma Wk_cont (k : ℕ) : Continuous (Wk A K θs ς k) :=
  continuous_iff_continuousAt.2 fun θ => (Wk_hasDerivAt hς k θ).continuousAt

lemma ς_le (k : ℕ) : ς k ≤ ς 0 := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    have h := hsep n
    have := hς (n + 1)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

lemma WW_nonneg (hA : 0 ≤ A) (θ : ℝ) : 0 ≤ WW A K θs ς θ := by
  by_cases h : ∃ k, Act θs ς k θ
  · obtain ⟨k, hk⟩ := h; rw [WW_eq hς hsep hk]; exact Wk_nonneg hς hA k θ
  · push_neg at h; rw [WW_zero hς hsep h]

lemma WW_le (hA : 0 ≤ A) (θ : ℝ) : WW A K θs ς θ ≤ A * ς 0 := by
  have h0 : 0 ≤ A * ς 0 := mul_nonneg hA (hς 0).le
  by_cases h : ∃ k, Act θs ς k θ
  · obtain ⟨k, hk⟩ := h; rw [WW_eq hς hsep hk]
    refine (Wk_le hς hA k θ).trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact ς_le hς hsep k
  · push_neg at h; rw [WW_zero hς hsep h]; exact h0

lemma exists_N {d : ℝ} (hd : 0 < d) : ∃ N : ℕ, ∀ k, N ≤ k → ς k * (2 * k + 3) < d := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < d / (ς 0 * 3 + 1) by
    have := hς 0; positivity) (show (1 / 3 : ℝ) < 1 by norm_num)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := r_anti hς hsep hk
  have h2 := r_le hς hsep N
  have h3 : ς 0 * 3 / 3 ^ N = ς 0 * 3 * (1 / 3) ^ N := by rw [one_div_pow]; ring
  have h0 := hς 0
  rw [lt_div_iff₀ (by positivity)] at hN
  have h4 : ς 0 * 3 * (1 / 3) ^ N < d := by
    have hp : 0 ≤ (1 / 3 : ℝ) ^ N := by positivity
    nlinarith
  linarith

lemma WW_local {θ : ℝ} (hθ : θ < θs) : ∃ N : ℕ, ∀ y, |y - θ| < (θs - θ) / 2 →
    WW A K θs ς y = ∑ k ∈ Finset.range N, Wk A K θs ς k y ∧
    WW' A K θs ς y = ∑ k ∈ Finset.range N, Wk' A K θs ς k y := by
  obtain ⟨N, hN⟩ := exists_N hς hsep (show 0 < (θs - θ) / 2 by linarith)
  refine ⟨N, fun y hy => ?_⟩
  have hy' := abs_lt.1 hy
  have hna : ∀ k ∉ Finset.range N, ¬ Act θs ς k y := by
    intro k hk ha
    have := hN k (by simpa using hk)
    linarith [ha.2]
  exact ⟨tsum_eq_sum fun k hk => Wk_zero hς (hna k hk),
    tsum_eq_sum fun k hk => Wk'_zero hς (hna k hk)⟩

lemma WW_hasDerivAt (hA : 0 ≤ A) (θ : ℝ) : HasDerivAt (WW A K θs ς) (WW' A K θs ς θ) θ := by
  rcases lt_trichotomy θ θs with hθ | hθ | hθ
  · obtain ⟨N, hN⟩ := WW_local hς hsep hθ
    have hball : ∀ᶠ y in 𝓝 θ, |y - θ| < (θs - θ) / 2 := by
      have : Metric.ball θ ((θs - θ) / 2) ∈ 𝓝 θ := Metric.ball_mem_nhds θ (by linarith)
      filter_upwards [this] with y hy
      rwa [Metric.mem_ball, Real.dist_eq] at hy
    have heq : WW A K θs ς =ᶠ[𝓝 θ] fun y => ∑ k ∈ Finset.range N, Wk A K θs ς k y := by
      filter_upwards [hball] with y hy using (hN y hy).1
    rw [(hN θ (by simp; linarith)).2]
    have hs : HasDerivAt (fun y => ∑ k ∈ Finset.range N, Wk A K θs ς k y)
        (∑ k ∈ Finset.range N, Wk' A K θs ς k θ) θ :=
      HasDerivAt.fun_sum fun k _ => Wk_hasDerivAt hς k θ
    exact hs.congr_of_eventuallyEq heq
  · -- the accumulation point
    subst hθ
    have hW0 : WW A K θ ς θ = 0 := WW_zero hς hsep fun k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hW'0 : WW' A K θ ς θ = 0 := WW'_zero hς hsep fun k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [hW'0, hasDerivAt_iff_isLittleO, hW0]
    simp only [sub_zero, smul_zero]
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
    have hδ : 0 < ς N * (2 * N + 2) := mul_pos (hς N) (by positivity)
    have : Metric.ball θ (ς N * (2 * N + 2)) ∈ 𝓝 θ := Metric.ball_mem_nhds θ hδ
    filter_upwards [this] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (WW_nonneg hς hsep hA y)]
    by_cases h : ∃ k, Act θ ς k y
    · obtain ⟨k, hk⟩ := h
      rw [WW_eq hς hsep hk]
      have hkN : N ≤ k := by
        by_contra hlt
        push_neg at hlt
        have h1 := low_ge hς hsep hlt
        have h2 : ς N * (2 * N + 2) ≤ ς N * (2 * N + 3) := by nlinarith [hς N]
        have h3 := abs_lt.1 hy
        linarith [hk.1]
      have hd : ς k * (2 * k + 2) < |y - θ| := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hk.1, mul_pos (hς k) (by positivity : (0:ℝ) < 2 * k + 2)])]
        exact hk.1
      have hkk : (N : ℝ) ≤ k := by exact_mod_cast hkN
      have hε' : A ≤ ε * (2 * k + 2) := by
        rw [div_lt_iff₀ hε] at hN; nlinarith
      calc Wk A K θ ς k y ≤ A * ς k := Wk_le hς hA k y
        _ ≤ ε * (2 * k + 2) * ς k := mul_le_mul_of_nonneg_right hε' (hς k).le
        _ = ε * (ς k * (2 * k + 2)) := by ring
        _ ≤ ε * |y - θ| := mul_le_mul_of_nonneg_left hd.le hε.le
    · push_neg at h; rw [WW_zero hς hsep h]; positivity
  · -- right of the accumulation point: everything vanishes
    have hna : ∀ y, θs < y → ∀ k, ¬ Act θs ς k y := fun y hy k ha => by
      have := ha.1; have := hς k
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have heq : WW A K θs ς =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hθ] with y hy using WW_zero hς hsep (hna y hy)
    rw [WW'_zero hς hsep (hna θ hθ)]
    exact (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq heq

omit hsep in
lemma Wk'_le_ind (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) (θ : ℝ) :
    |Wk' A K θs ς k θ| ≤ (Ioo (θs - ς k * (2 * k + 3)) (θs - ς k * (2 * k + 2))).indicator
      (fun _ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))))) θ := by
  by_cases h : Act θs ς k θ
  · rw [indicator_of_mem (by constructor <;> linarith [h.1, h.2])]
    exact Wk'_bound hς hA hK k θ
  · rw [Wk'_zero hς h, abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

omit hsep in
lemma Wk'_int (hA : 0 ≤ A) (hK : 0 ≤ K) (k : ℕ) :
    Integrable (fun θ => |Wk' A K θs ς k θ|) ∧
      ∫ θ, |Wk' A K θs ς k θ| ≤ A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k := by
  set C := A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ))))
  set I := Ioo (θs - ς k * (2 * k + 3)) (θs - ς k * (2 * k + 2))
  have hI : Integrable (I.indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp [I]))
  have hi : Integrable (fun θ => |Wk' A K θs ς k θ|) :=
    hI.mono' (Wk'_cont k).abs.aestronglyMeasurable (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_abs]; exact Wk'_le_ind hς hA hK k θ)
  refine ⟨hi, ?_⟩
  calc ∫ θ, |Wk' A K θs ς k θ| ≤ ∫ θ, I.indicator (fun _ => C) θ :=
        integral_mono hi hI (fun θ => Wk'_le_ind hς hA hK k θ)
    _ = C * ς k := by
        rw [integral_indicator measurableSet_Ioo, setIntegral_const]
        have hk := hς k
        rw [Real.volume_real_Ioo_of_le (by nlinarith), smul_eq_mul]
        ring

omit hς hsep in
/-- Integrability of a nonnegative series of integrable functions. -/
lemma int_tsum_nonneg {f : ℕ → ℝ → ℝ} (hf0 : ∀ k x, 0 ≤ f k x) (hfi : ∀ k, Integrable (f k))
    (hs : ∀ x, Summable (fun k => f k x)) (hsum : Summable (fun k => ∫ x, f k x)) :
    Integrable (fun x => ∑' k, f k x) ∧ ∫ x, ∑' k, f k x = ∑' k, ∫ x, f k x := by
  have hsum' : Summable (fun k => ∫ x, ‖f k x‖) := by
    refine hsum.congr fun k => ?_
    congr 1; funext x; rw [Real.norm_eq_abs, abs_of_nonneg (hf0 k x)]
  refine ⟨?_, (integral_tsum_of_summable_integral_norm hfi hsum').symm⟩
  have hmeas : AEStronglyMeasurable (fun x => ∑' k, f k x) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n x => ∑ k ∈ Finset.range n, f k x) (fun n => ?_) ?_
    · exact (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hfi k).aestronglyMeasurable)
    · exact Eventually.of_forall fun x => (hs x).hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  unfold HasFiniteIntegral
  have h1 : ∀ x, ‖∑' k, f k x‖ₑ = ∑' k, ENNReal.ofReal (f k x) := by
    intro x
    rw [Real.enorm_eq_ofReal (tsum_nonneg (hf0 · x)), ENNReal.ofReal_tsum_of_nonneg (hf0 · x) (hs x)]
  simp_rw [h1]
  rw [lintegral_tsum (fun k => (hfi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  have h2 : ∀ k, ∫⁻ x, ENNReal.ofReal (f k x) = ENNReal.ofReal (∫ x, f k x) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (hf0 k))).symm
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (hf0 k)) hsum]
  exact ENNReal.ofReal_lt_top

lemma gW_props (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k)) :
    Integrable (gW A K θs ς) ∧
      ∫ θ, gW A K θs ς θ ≤ ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * ς k ∧
      (∀ θ, 0 ≤ gW A K θs ς θ) ∧ ∀ θ, |WW' A K θs ς θ| ≤ gW A K θs ς θ := by
  have hs : ∀ θ, Summable (fun k => |Wk' A K θs ς k θ|) := by
    intro θ
    by_cases h : ∃ k, Act θs ς k θ
    · obtain ⟨k, hk⟩ := h
      refine summable_of_ne_finset_zero (s := {k}) fun j hj => ?_
      rw [Wk'_zero hς (fun ha => (Finset.mem_singleton.not.1 hj) (act_unique hς hsep ha hk)),
        abs_zero]
    · push_neg at h
      refine summable_of_ne_finset_zero (s := ∅) fun j _ => ?_
      rw [Wk'_zero hς (h j), abs_zero]
  have hint : Summable (fun k => ∫ θ, |Wk' A K θs ς k θ|) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun θ => abs_nonneg _)
      (fun k => (Wk'_int hς hA hK k).2) hsum
  obtain ⟨hi, he⟩ := int_tsum_nonneg (fun k θ => abs_nonneg _) (fun k => (Wk'_int hς hA hK k).1)
    hs hint
  refine ⟨hi, ?_, fun θ => tsum_nonneg fun k => abs_nonneg _, fun θ => ?_⟩
  · unfold gW; rw [he]
    exact hint.tsum_le_tsum (fun k => (Wk'_int hς hA hK k).2) hsum
  · unfold gW
    by_cases h : ∃ k, Act θs ς k θ
    · obtain ⟨k, hk⟩ := h
      rw [WW'_eq hς hsep hk]
      exact (hs θ).le_tsum k (fun j _ => abs_nonneg _)
    · push_neg at h
      rw [WW'_zero hς hsep h, abs_zero]
      exact tsum_nonneg fun k => abs_nonneg _

end basic

end

end ReputationExit.CW


/-!
# PW2: the prior `p = h (1 + W̃) / Z` with symmetric comb wiggles, and Assumption 3.
-/

namespace ReputationExit.CW

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB

noncomputable section

variable {A K θs mu : ℝ} {sc : ℕ → ℝ}

/-- Symmetrized wiggles `W̃(θ) = W(θ) + W(2μ - θ)`. -/
def Wt (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ := WW A K θs sc θ + WW A K θs sc (2 * mu - θ)

/-- Its derivative. -/
def Wt' (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  WW' A K θs sc θ - WW' A K θs sc (2 * mu - θ)

/-- The dominating function. -/
def gt2 (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ := gW A K θs sc θ + gW A K θs sc (2 * mu - θ)

section
variable (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hA : 0 ≤ A)
include hς hsep hA

lemma Wt_hasDerivAt (θ : ℝ) : HasDerivAt (Wt A K θs mu sc) (Wt' A K θs mu sc θ) θ := by
  unfold Wt Wt'
  have h1 := WW_hasDerivAt hς hsep hA (K := K) (θs := θs) θ
  have h2 : HasDerivAt (fun θ => WW A K θs sc (2 * mu - θ)) (WW' A K θs sc (2 * mu - θ) * (-1)) θ :=
    (WW_hasDerivAt hς hsep hA (2 * mu - θ)).comp θ ((hasDerivAt_id θ).const_sub (2 * mu))
  exact (h1.add h2).congr_deriv (by ring)

lemma Wt_nonneg (θ : ℝ) : 0 ≤ Wt A K θs mu sc θ :=
  add_nonneg (WW_nonneg hς hsep hA θ) (WW_nonneg hς hsep hA _)

lemma Wt_le (θ : ℝ) : Wt A K θs mu sc θ ≤ 2 * (A * sc 0) := by
  unfold Wt; linarith [WW_le hς hsep hA (K := K) (θs := θs) θ, WW_le hς hsep hA (K := K) (θs := θs) (2 * mu - θ)]

lemma Wt_cont : Continuous (Wt A K θs mu sc) :=
  continuous_iff_continuousAt.2 fun θ => (Wt_hasDerivAt hς hsep hA θ).continuousAt

omit hς hsep hA in
lemma Wt_symm (x : ℝ) : Wt A K θs mu sc (mu + x) = Wt A K θs mu sc (mu - x) := by
  unfold Wt
  rw [show 2 * mu - (mu + x) = mu - x by ring, show 2 * mu - (mu - x) = mu + x by ring, add_comm]

lemma gt2_props (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k)) :
    Integrable (gt2 A K θs mu sc) ∧
      ∫ θ, gt2 A K θs mu sc θ ≤ 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ∧
      (∀ θ, 0 ≤ gt2 A K θs mu sc θ) ∧ ∀ θ, |Wt' A K θs mu sc θ| ≤ gt2 A K θs mu sc θ := by
  obtain ⟨hi, hle, h0, hb⟩ := gW_props hς hsep hA hK hsum (θs := θs)
  have hi2 : Integrable (fun θ => gW A K θs sc (2 * mu - θ)) := hi.comp_sub_left (2 * mu)
  have he2 : ∫ θ, gW A K θs sc (2 * mu - θ) = ∫ θ, gW A K θs sc θ :=
    integral_sub_left_eq_self _ _ (2 * mu)
  refine ⟨hi.add hi2, ?_, fun θ => add_nonneg (h0 θ) (h0 _), fun θ => ?_⟩
  · unfold gt2; rw [integral_add hi hi2, he2]; linarith
  · unfold Wt' gt2
    calc |WW' A K θs sc θ - WW' A K θs sc (2 * mu - θ)|
        ≤ |WW' A K θs sc θ| + |WW' A K θs sc (2 * mu - θ)| := abs_sub _ _
      _ ≤ _ := add_le_add (hb θ) (hb _)

end

/-! ## The prior -/

/-- The normalizing constant. -/
def Zp (h : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) : ℝ := ∫ t, h t * (1 + Wt A K θs mu sc t)

/-- The prior density. -/
def pr (h : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  h θ * (1 + Wt A K θs mu sc θ) / Zp h A K θs mu sc

/-- Its derivative. -/
def pr' (h h' : ℝ → ℝ) (A K θs mu : ℝ) (sc : ℕ → ℝ) (θ : ℝ) : ℝ :=
  (h' θ * (1 + Wt A K θs mu sc θ) + h θ * Wt' A K θs mu sc θ) / Zp h A K θs mu sc

section prior
variable {h h' : ℝ → ℝ} {S Hb : ℝ}
  (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hA : 0 ≤ A)
  (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
  (hhi : Integrable h)
include hς hsep hA hhd hhpos hhb hhi

lemma hW_int : Integrable (fun t => h t * (1 + Wt A K θs mu sc t)) := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  refine (hhi.mul_const (1 + 2 * (A * sc 0))).mono'
    (hc.mul (continuous_const.add (Wt_cont hς hsep hA))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have h2 := Wt_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hhpos t).le (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) (hhpos t).le

lemma Zp_pos : 0 < Zp h A K θs mu sc := by
  unfold Zp
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  have hp : ∀ t, 0 < h t * (1 + Wt A K θs mu sc t) := fun t =>
    mul_pos (hhpos t) (by linarith [Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t])
  rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (hW_int hς hsep hA hhd hhpos hhb hhi)]
  have : Function.support (fun t => h t * (1 + Wt A K θs mu sc t)) = univ := by
    ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hp t).ne'
  rw [this]; simp

lemma pr_hasDerivAt (t : ℝ) : HasDerivAt (pr h A K θs mu sc) (pr' h h' A K θs mu sc t) t := by
  unfold pr pr'
  have h2 : HasDerivAt (fun t => 1 + Wt A K θs mu sc t) (Wt' A K θs mu sc t) t :=
    (Wt_hasDerivAt hς hsep hA t).const_add 1
  exact ((hhd t).mul h2).div_const (Zp h A K θs mu sc)

lemma pr_pos (t : ℝ) : 0 < pr h A K θs mu sc t := by
  unfold pr
  exact div_pos (mul_pos (hhpos t) (by linarith [Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t]))
    (Zp_pos hς hsep hA hhd hhpos hhb hhi)

lemma pr_bdd : BddAbove (Set.range (pr h A K θs mu sc)) := by
  refine ⟨Hb * (1 + 2 * (A * sc 0)) / Zp h A K θs mu sc, ?_⟩
  rintro _ ⟨t, rfl⟩
  unfold pr
  have hZ := Zp_pos hς hsep hA hhd hhpos hhb hhi (K := K) (θs := θs) (mu := mu)
  apply div_le_div_of_nonneg_right _ hZ.le
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have h2 := Wt_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
  exact mul_le_mul (hhb t) (by linarith) (by linarith) (le_trans (hhpos t).le (hhb t))

lemma pr_int : Integrable (pr h A K θs mu sc) :=
  (hW_int hς hsep hA hhd hhpos hhb hhi).div_const _

lemma pr_one : ∫ t, pr h A K θs mu sc t = 1 := by
  unfold pr
  rw [integral_div]
  exact div_self (Zp_pos hς hsep hA hhd hhpos hhb hhi).ne'

lemma pr_symm (hhs : ∀ x, h (mu + x) = h (mu - x)) (x : ℝ) :
    pr h A K θs mu sc (mu + x) = pr h A K θs mu sc (mu - x) := by
  unfold pr; rw [hhs, Wt_symm]

lemma pr'_bound (hS : ∀ t, |h' t| ≤ S * h t) (hS0 : 0 ≤ S) (hK : 0 ≤ K)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (t : ℝ) : |pr' h h' A K θs mu sc t| ≤ (S + gt2 A K θs mu sc t) * pr h A K θs mu sc t := by
  unfold pr pr'
  have hZ := Zp_pos hς hsep hA hhd hhpos hhb hhi (K := K) (θs := θs) (mu := mu)
  have h1 := Wt_nonneg hς hsep hA (K := K) (θs := θs) (mu := mu) t
  have hg := (gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)).2.2.2 t
  have hg0 := (gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)).2.2.1 t
  rw [abs_div, abs_of_pos hZ, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hZ.le
  have hpos := hhpos t
  calc |h' t * (1 + Wt A K θs mu sc t) + h t * Wt' A K θs mu sc t|
      ≤ |h' t| * (1 + Wt A K θs mu sc t) + h t * |Wt' A K θs mu sc t| := by
        calc _ ≤ |h' t * (1 + Wt A K θs mu sc t)| + |h t * Wt' A K θs mu sc t| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + Wt A K θs mu sc t),
                abs_of_pos hpos]
    _ ≤ S * h t * (1 + Wt A K θs mu sc t) + h t * gt2 A K θs mu sc t := by
        gcongr; exact hS t
    _ ≤ (S + gt2 A K θs mu sc t) * (h t * (1 + Wt A K θs mu sc t)) := by
        nlinarith [mul_nonneg hg0 (mul_nonneg hpos.le h1)]

end prior

/-- **Assumption 3 for comb-wiggle priors under tail comb noise.** -/
theorem a3_wiggle (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A θs : ℝ) (hA : 0 ≤ A) (sc : ℕ → ℝ) (hς : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (ς : ℝ) (hς0 : 0 < ς) (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2)) :
    (⟨cmax, hcmax, kappa, mu, pr h A K θs mu sc, qtail a K⟩ : RegimeGame).Assumption3 ς := by
  obtain ⟨hgi, hgle, hg0, -⟩ := gt2_props hς hsep hA hK hsum (θs := θs) (mu := mu)
  exact a3_tail a K ha hK cmax hcmax kappa mu (pr h A K θs mu sc) (pr' h h' A K θs mu sc)
    (gt2 A K θs mu sc) S _ ς hς0 (pr_hasDerivAt hς hsep hA hhd hhpos hhb hhi)
    (pr_pos hς hsep hA hhd hhpos hhb hhi) (pr_bdd hς hsep hA hhd hhpos hhb hhi)
    (pr_int hς hsep hA hhd hhpos hhb hhi) (pr_one hς hsep hA hhd hhpos hhb hhi)
    (pr_symm hς hsep hA hhd hhpos hhb hhi hhs) hmu hg0 hgi le_rfl
    (pr'_bound hς hsep hA hhd hhpos hhb hhi hS hS0 hK hsum) hS0 hSς (hgle.trans hG)

end

end ReputationExit.CW


/-!
# CF2: the resonance term of the `k`-th prior wiggle against the `(k+1)`-st noise packet.

At noise level `ς = sc k` the signed posterior mass receives the contribution
`∫ h W_k q((y-t)/ς) dt = Z0(y) + Π(y)`, where `Z0` uses the smooth part `sech/Zn` of the noise and
`Π` the comb packet.  On the lattice `y = θs + ς j/(2M)` the term `Π` vanishes exactly for odd `j`
and is bounded below by an explicit positive constant for even `j`.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

lemma sech_ge (e : ℝ) : exp (-|e|) ≤ 1 / cosh e := by
  have := qu_ge (g := fun _ => (0 : ℝ)) (fun _ => le_rfl) e
  unfold qu at this; simp only [add_zero, mul_one] at this; exact this

lemma sech_le (e : ℝ) : 1 / cosh e ≤ 2 * exp (-|e|) := by
  have := qu_le (g := fun _ => (0 : ℝ)) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) e
  unfold qu at this; simp only [add_zero, mul_one, one_mul] at this; exact this

lemma sech_pos (e : ℝ) : 0 < 1 / cosh e := one_div_pos.2 (cosh_pos e)

lemma sech_hasDerivAt (x : ℝ) : HasDerivAt (fun e => 1 / cosh e) (-(sinh x / cosh x ^ 2)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have h2 : HasDerivAt (fun e => 1 / cosh e) ((0 * cosh x - 1 * sinh x) / cosh x ^ 2) x := h
  rw [show -(sinh x / cosh x ^ 2) = (0 * cosh x - 1 * sinh x) / cosh x ^ 2 by ring]
  exact h2

lemma abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  have h := cosh_sq x
  have hc := cosh_pos x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (sinh x)]

/-- `sech` is `2 e^{-E}`-Lipschitz on `[E, ∞)`. -/
lemma sech_lip {E e e' : ℝ} (hE : 0 ≤ E) (he : E ≤ e) (hee : e ≤ e') :
    |1 / cosh e' - 1 / cosh e| ≤ 2 * exp (-E) * (e' - e) := by
  rcases eq_or_lt_of_le hee with h | h
  · subst h; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun e => 1 / cosh e)
    (fun x => -(sinh x / cosh x ^ 2)) h
    (fun x _ => (sech_hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x _ => sech_hasDerivAt x)
  have hpos : 0 < e' - e := by linarith
  have heq : 1 / cosh e' - 1 / cosh e = -(sinh c / cosh c ^ 2) * (e' - e) := by
    rw [hcd]; field_simp
  rw [heq, abs_mul, abs_of_pos hpos]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  have hcp := cosh_pos c
  have h1 : |-(sinh c / cosh c ^ 2)| ≤ 1 / cosh c := by
    rw [abs_neg, abs_div, abs_of_pos (pow_pos hcp 2), div_le_div_iff₀ (pow_pos hcp 2) hcp]
    nlinarith [abs_sinh_le_cosh c]
  have h2 := sech_le c
  have h3 : exp (-|c|) ≤ exp (-E) := by
    apply exp_le_exp.2
    have : E ≤ |c| := le_trans (le_trans he hc.1.le) (le_abs_self c)
    linarith
  linarith

/-! ## The comb integral -/

lemma max_sq_sq (x : ℝ) : (max x 0 ^ 2) ^ 2 + (max (-x) 0 ^ 2) ^ 2 = x ^ 4 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -x)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x ≤ 0)]; ring

lemma Bc_sq_sum (v : ℝ) :
    1 / 2 ≤ Bc v ^ 2 + Bc (v + 1 / 4) ^ 2 + Bc (v + 1 / 2) ^ 2 + Bc (v + 3 / 4) ^ 2 := by
  unfold Bc psi
  have e1 : cos (2 * π * (v + 1 / 4)) = -sin (2 * π * v) := by
    rw [show 2 * π * (v + 1 / 4) = 2 * π * v + π / 2 by ring, cos_add_pi_div_two]
  have e2 : cos (2 * π * (v + 1 / 2)) = -cos (2 * π * v) := by
    rw [show 2 * π * (v + 1 / 2) = 2 * π * v + π by ring, cos_add_pi]
  have e3 : cos (2 * π * (v + 3 / 4)) = sin (2 * π * v) := by
    rw [show 2 * π * (v + 3 / 4) = (2 * π * v + π / 2) + π by ring, cos_add_pi,
      cos_add_pi_div_two, neg_neg]
  rw [e1, e2, e3]
  have h1 := max_sq_sq (cos (2 * π * v))
  have h2 := max_sq_sq (sin (2 * π * v))
  have hcs := sin_sq_add_cos_sq (2 * π * v)
  have key : 1 / 2 ≤ cos (2 * π * v) ^ 4 + sin (2 * π * v) ^ 4 := by
    have hid : cos (2 * π * v) ^ 4 + sin (2 * π * v) ^ 4 =
        ((sin (2 * π * v) ^ 2 + cos (2 * π * v) ^ 2) ^ 2 +
          (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2) ^ 2) / 2 := by ring
    rw [hid, hcs]
    nlinarith [sq_nonneg (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2)]
  linarith

lemma int_comb {M : ℝ} (hM : 8 ≤ M) : 1 / 64 ≤ ∫ u in (3 / 8 : ℝ)..(5 / 8), Bc (M * u) ^ 2 := by
  have hM0 : 0 < M := by linarith
  set F : ℝ → ℝ := fun u => Bc (M * u) ^ 2 with hF
  have hFc : Continuous F := (Bc_cont.comp (continuous_const.mul continuous_id)).pow 2
  have hF0 : ∀ u, 0 ≤ F u := fun u => sq_nonneg _
  have hM8 : 1 / M ≤ 1 / 8 := by rw [div_le_div_iff₀ hM0 (by norm_num)]; linarith
  have hb : (3 / 8 : ℝ) ≤ 5 / 8 - 1 / M := by linarith
  have hshift : ∀ r : ℝ, 0 ≤ r → r ≤ 3 →
      ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), Bc (M * u + r / 4) ^ 2 ≤
        ∫ u in (3 / 8 : ℝ)..(5 / 8), F u := by
    intro r hr0 hr3
    have e : ∀ u, Bc (M * u + r / 4) ^ 2 = F (u + r / (4 * M)) := fun u => by
      simp only [hF]; congr 2; field_simp
    simp_rw [e]
    rw [intervalIntegral.integral_comp_add_right F (r / (4 * M))]
    have hd0 : 0 ≤ r / (4 * M) := by positivity
    have hd1 : r / (4 * M) ≤ 1 / M := by
      rw [div_le_div_iff₀ (by positivity) hM0]; nlinarith
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Eventually.of_forall fun u => hF0 u
    · exact hFc.intervalIntegrable _ _
  have hci : ∀ r : ℝ, IntervalIntegrable (fun u => Bc (M * u + r / 4) ^ 2) volume (3 / 8 : ℝ)
      (5 / 8 - 1 / M) := fun r =>
    ((Bc_cont.comp ((continuous_const.mul continuous_id).add continuous_const)).pow 2
      ).intervalIntegrable _ _
  have hsum : ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), (1 / 2 : ℝ) ≤
      ∫ u in (3 / 8 : ℝ)..(5 / 8 - 1 / M), (Bc (M * u + 0 / 4) ^ 2 + Bc (M * u + 1 / 4) ^ 2 +
        Bc (M * u + 2 / 4) ^ 2 + Bc (M * u + 3 / 4) ^ 2) := by
    apply intervalIntegral.integral_mono_on hb intervalIntegrable_const
    · exact (((hci 0).add (hci 1)).add (hci 2)).add (hci 3)
    · intro u _
      have := Bc_sq_sum (M * u)
      norm_num at this ⊢
      linarith
  rw [intervalIntegral.integral_add (((hci 0).add (hci 1)).add (hci 2)) (hci 3),
    intervalIntegral.integral_add ((hci 0).add (hci 1)) (hci 2),
    intervalIntegral.integral_add (hci 0) (hci 1), intervalIntegral.integral_const,
    smul_eq_mul] at hsum
  have s0 := hshift 0 le_rfl (by norm_num)
  have s1 := hshift 1 (by norm_num) (by norm_num)
  have s2 := hshift 2 (by norm_num) (by norm_num)
  have s3 := hshift 3 (by norm_num) (by norm_num)
  have : (5 / 8 - 1 / M - 3 / 8) * (1 / 2) ≤ 4 * ∫ u in (3 / 8 : ℝ)..(5 / 8), F u := by linarith
  have h16 : 1 / 16 ≤ (5 / 8 - 1 / M - 3 / 8) * (1 / 2) := by nlinarith
  linarith

/-! ## Integrability from an indicator bound -/

lemma int_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ}
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : Integrable φ := by
  have hI : Integrable ((Ioo L R).indicator (fun _ => C)) :=
    (integrableOn_const (μ := volume) (s := Ioo L R) (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
  exact hI.mono' hφ.aestronglyMeasurable (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]; exact hb t)

lemma int_le_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ} (hLR : L ≤ R)
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : ∫ t, φ t ≤ C * (R - L) := by
  have hI : Integrable ((Ioo L R).indicator (fun _ => C)) :=
    (integrableOn_const (μ := volume) (s := Ioo L R) (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioo
  have h1 := integral_mono (int_of_ind hφ hb) hI (fun t => (le_abs_self _).trans (hb t))
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le hLR,
    smul_eq_mul] at h1
  linarith


lemma int_abs_le_of_ind {φ : ℝ → ℝ} (hφ : Continuous φ) {L R C : ℝ} (hLR : L ≤ R)
    (hb : ∀ t, |φ t| ≤ (Ioo L R).indicator (fun _ => C) t) : |∫ t, φ t| ≤ C * (R - L) := by
  refine (abs_integral_le_integral_abs).trans ?_
  exact int_le_of_ind hφ.abs hLR (fun t => by rw [abs_abs]; exact hb t)

lemma FF_neg_zero {K e : ℝ} (he : 0 ≤ e) : FF K (-e) = 0 := by
  rw [FF_eq (x := -e) (by simp) K]
  unfold tp
  apply Pk_zero_of
  simp only [mem_Ioo, not_and_or, not_lt]
  left
  have : (0 : ℝ) ≤ ((nidx (-e) : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

lemma FF_at {K : ℝ} {n : ℕ} {e : ℝ} (he : e - 2 * ((n : ℕ) : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    FF K e = tp K n e := by
  rw [FF_eq (x := e) (by simp) K]
  congr 1
  unfold nidx
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [Nat.floor_eq_iff (by linarith [he.1])]
  constructor <;> linarith [he.1, he.2]

lemma env_ge {x r : ℝ} (hr : r ≤ 1) (hx : |4 * (x - 1 / 2)| ≤ r) : (1 - r ^ 2) ^ 2 ≤ env x := by
  unfold env phi psi
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hx
  have hv : (4 * (x - 1 / 2)) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [max_eq_left (by linarith)]
  exact pow_le_pow_left₀ h1 (by linarith) 2

/-! ## The `k`-th wiggle against the noise -/

section wig
variable (h : ℝ → ℝ) (A K θs a : ℝ) (sc : ℕ → ℝ) (k : ℕ)

/-- `h W_k`. -/
def gk (t : ℝ) : ℝ := h t * Wk A K θs sc k t

/-- Smooth part of the resonance term. -/
def Z0 (y : ℝ) : ℝ := ∫ t, gk h A K θs sc k t * (1 / cosh ((y - t) / sc k) / Zn (gt a K))

/-- Comb part of the resonance term. -/
def Pi (y : ℝ) : ℝ := ∫ t, gk h A K θs sc k t *
  (a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) * tp K (k + 1) ((y - t) / sc k)))

variable {h A K θs a sc k}

lemma Wk_ne_supp {t : ℝ} (ht : Wk A K θs sc k t ≠ 0) :
    (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  by_contra hc
  apply ht
  unfold Wk tp
  rw [Pk_zero_of hc]; ring

lemma act_iff {t : ℝ} : Act θs sc k t ↔ t ∈ Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2)) := by
  unfold Act; simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

section hyps
variable (hς : ∀ j, 0 < sc j) (hA : 0 ≤ A) (ha : 0 ≤ a) (hhc : Continuous h)
  (hh0 : ∀ t, 0 ≤ h t) {hhi : ℝ} (hhi_le : ∀ t, Act θs sc k t → h t ≤ hhi)

include hς hA hh0 hhi_le in
lemma gk_ind (C : ℝ) (hC : 0 ≤ C) (w : ℝ → ℝ) (hw : ∀ t, Wk A K θs sc k t ≠ 0 → |w t| ≤ C) (t : ℝ) :
    |gk h A K θs sc k t * w t| ≤
      (Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2))).indicator
        (fun _ => hhi * (A * sc k) * C) t := by
  by_cases hW : Wk A K θs sc k t = 0
  · have : gk h A K θs sc k t = 0 := by unfold gk; rw [hW, mul_zero]
    rw [this, zero_mul, abs_zero]
    by_cases hm : t ∈ Ioo (θs - sc k * (2 * k + 3)) (θs - sc k * (2 * k + 2))
    · rw [indicator_of_mem hm]
      have hact := act_iff.2 hm
      have h1 := hhi_le t hact
      have h2 := hh0 t
      exact mul_nonneg (mul_nonneg (h2.trans h1) (mul_nonneg hA (hς k).le)) hC
    · rw [indicator_of_notMem hm]
  · have hact : Act θs sc k t := act_of_tp hς (Wk_ne_supp hW)
    rw [indicator_of_mem (act_iff.1 hact)]
    have h1 := hhi_le t hact
    have h2 := hh0 t
    have h3 := Wk_nonneg (K := K) (θs := θs) hς hA k t
    have h4 := Wk_le (K := K) (θs := θs) hς hA k t
    have h5 := hw t hW
    unfold gk
    rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h3]
    have : h t * Wk A K θs sc k t ≤ hhi * (A * sc k) := mul_le_mul h1 h4 h3 (h2.trans h1)
    calc h t * Wk A K θs sc k t * |w t| ≤ hhi * (A * sc k) * |w t| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by
          have := mul_nonneg h2 h3; linarith)

include hς hhc in
lemma gk_cont : Continuous (gk h A K θs sc k) := hhc.mul (Wk_cont hς k)

include hς hA hh0 hhi_le hhc in
lemma gkw_int (w : ℝ → ℝ) (hwc : Continuous w) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ t, |w t| ≤ C) :
    Integrable (fun t => gk h A K θs sc k t * w t) :=
  int_of_ind ((gk_cont hς hhc).mul hwc) (gk_ind hς hA hh0 hhi_le C hC w (fun t _ => hw t))

omit hhi_le in
include hς in
lemma e_mem {y t : ℝ} (hW : Wk A K θs sc k t ≠ 0) (hy : |y - θs| ≤ sc k / 8) :
    (y - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
  have hσ := hς k
  have hu := Wk_ne_supp hW
  have hy' : |(y - θs) / sc k| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]; linarith
  have hed : (y - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) =
      ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) + (y - θs) / sc k := by
    field_simp; ring
  rw [hed]
  have := abs_le.1 hy'
  constructor <;> linarith [hu.1, hu.2]

lemma sech_div_le (hZ : 0 < Zn (gt a K)) (e : ℝ) : |1 / cosh e / Zn (gt a K)| ≤ 1 / Zn (gt a K) := by
  rw [abs_of_nonneg (div_nonneg (sech_pos e).le hZ.le)]
  apply div_le_div_of_nonneg_right _ hZ.le
  rw [div_le_one (cosh_pos e)]; exact one_le_cosh e

lemma comb_le (ha : 0 ≤ a) (hZ : 0 < Zn (gt a K)) (e : ℝ) :
    |a / Zn (gt a K) * (1 / cosh e * tp K (k + 1) e)| ≤ a / Zn (gt a K) := by
  have h1 : 1 / cosh e ≤ 1 := by rw [div_le_one (cosh_pos e)]; exact one_le_cosh e
  have h2 := sech_pos e
  have h3 : 0 ≤ tp K (k + 1) e := Pk_nonneg _ _
  have h4 : tp K (k + 1) e ≤ 1 := Pk_le_one _ _
  have h5 : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
  rw [abs_of_nonneg (mul_nonneg h5 (mul_nonneg h2.le h3))]
  calc a / Zn (gt a K) * (1 / cosh e * tp K (k + 1) e) ≤ a / Zn (gt a K) * (1 * 1) := by
        gcongr
    _ = _ := by ring

include hς hA ha hhc hh0 hhi_le in
/-- `∫ h W_k q = Z0 + Π` near `θs`. -/
lemma split (y : ℝ) (hy : |y - θs| ≤ sc k / 8) :
    ∫ t, gk h A K θs sc k t * qtail a K ((y - t) / sc k) =
      Z0 h A K θs a sc k y + Pi h A K θs a sc k y := by
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hpt : ∀ t, gk h A K θs sc k t * qtail a K ((y - t) / sc k) =
      gk h A K θs sc k t * (1 / cosh ((y - t) / sc k) / Zn (gt a K)) +
      gk h A K θs sc k t * (a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) *
        tp K (k + 1) ((y - t) / sc k))) := by
    intro t
    by_cases hW : Wk A K θs sc k t = 0
    · simp [gk, hW]
    have hmem := e_mem hς hW hy
    have hepos : 0 ≤ (y - t) / sc k := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hmem.1]
    have hq : qtail a K ((y - t) / sc k) = 1 / cosh ((y - t) / sc k) / Zn (gt a K) +
        a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) * tp K (k + 1) ((y - t) / sc k)) := by
      unfold qtail qn qu
      rw [show gt a K ((y - t) / sc k) = a * (FF K ((y - t) / sc k) + FF K (-((y - t) / sc k)))
        from rfl, FF_at hmem, FF_neg_zero hepos]
      field_simp; ring
    rw [hq]; ring
  simp_rw [hpt]
  have hc1 : Continuous (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hc2 : Continuous (fun t => a / Zn (gt a K) * (1 / cosh ((y - t) / sc k) *
      tp K (k + 1) ((y - t) / sc k))) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    refine continuous_const.mul ((continuous_const.div (continuous_cosh.comp this)
      (fun t => (cosh_pos _).ne')).mul ?_)
    exact ((Pk_cont _).comp (this.sub continuous_const))
  rw [integral_add (gkw_int hς hA hhc hh0 hhi_le _ hc1 _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _))
    (gkw_int hς hA hhc hh0 hhi_le _ hc2 _ (div_nonneg ha hZ.le) (fun t => comb_le ha hZ _))]
  rfl

omit hhi_le in
include hς in
lemma Pi_integrand (c t : ℝ) :
    gk h A K θs sc k t * (a / Zn (gt a K) * (1 / cosh ((θs + sc k * c - t) / sc k) *
      tp K (k + 1) ((θs + sc k * c - t) / sc k))) =
    a / Zn (gt a K) * (h t * (A * sc k)) * (1 / cosh ((θs + sc k * c - t) / sc k)) *
      (env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) *
        env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)) *
      (Bc (Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))) *
        Bc (Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) + Mf K (k + 1) * c)) := by
  have hσ := (hς k).ne'
  unfold gk Wk tp Pk
  have e1 : (θs + sc k * c - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) =
      (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c := by field_simp; ring
  rw [e1, mul_add]; ring

omit hhi_le in
include hς in
/-- Exact cancellation at odd lattice points. -/
lemma Pi_odd (hM : Mf K (k + 1) ≠ 0) (i : ℤ) :
    Pi h A K θs a sc k (θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1)))) = 0 := by
  unfold Pi
  have hz : ∀ t, gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1))) - t) / sc k) *
      tp K (k + 1) ((θs + sc k * ((2 * i + 1) / (2 * Mf K (k + 1))) - t) / sc k))) = 0 := by
    intro t
    rw [Pi_integrand hς]
    set v := Mf K (k + 1) * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    have e : v + Mf K (k + 1) * ((2 * i + 1) / (2 * Mf K (k + 1))) = (v + 1 / 2) + (i : ℝ) := by
      field_simp; ring
    rw [e, Bc_periodic, Bc_anti]; ring
  simp only [hz, integral_zero]

include hς hA ha hhc hh0 hhi_le in
/-- Positive resonance at even lattice points. -/
lemma Pi_even {hlo : ℝ} (hlo_le : ∀ t, Act θs sc k t → hlo ≤ h t) (hhlo : 0 ≤ hlo)
    (hM8 : 8 ≤ Mf K (k + 1)) (i : ℤ) (hi : |(i : ℝ) / Mf K (k + 1)| ≤ 1 / 16) :
    a * A * hlo * sc k ^ 2 * exp (-(2 * k + 3)) * (441 / 262144) / Zn (gt a K) ≤
      Pi h A K θs a sc k (θs + sc k * ((i : ℝ) / Mf K (k + 1))) := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  set M := Mf K (k + 1) with hMdef
  have hM0 : 0 < M := by linarith
  set c := (i : ℝ) / M with hc
  have hMc : M * c = i := by rw [hc]; field_simp
  have hca := abs_le.1 hi
  set F : ℝ → ℝ := fun t => gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * c - t) / sc k) * tp K (k + 1) ((θs + sc k * c - t) / sc k)))
    with hF
  have hFe : ∀ t, F t = a / Zn (gt a K) * (h t * (A * sc k)) *
      (1 / cosh ((θs + sc k * c - t) / sc k)) *
      (env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ)) *
        env ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)) *
      (Bc (M * ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))) ^ 2) := by
    intro t
    simp only [hF]
    rw [Pi_integrand hς, hMc, Bc_periodic]; ring
  have hF0 : ∀ t, 0 ≤ F t := by
    intro t; rw [hFe]
    have := sech_pos ((θs + sc k * c - t) / sc k)
    have := env_nonneg ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    have := env_nonneg ((θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) + c)
    have := hh0 t
    have : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    positivity
  have hc2 : Continuous (fun t => a / Zn (gt a K) * (1 / cosh ((θs + sc k * c - t) / sc k) *
      tp K (k + 1) ((θs + sc k * c - t) / sc k))) := by
    have : Continuous (fun t => (θs + sc k * c - t) / sc k) :=
      (continuous_const.sub continuous_id).div_const _
    refine continuous_const.mul ((continuous_const.div (continuous_cosh.comp this)
      (fun t => (cosh_pos _).ne')).mul ?_)
    exact ((Pk_cont _).comp (this.sub continuous_const))
  have hFi : Integrable F :=
    gkw_int hς hA hhc hh0 hhi_le _ hc2 _ (div_nonneg ha hZ.le) (fun t => comb_le ha hZ _)
  set L := θs - sc k * (2 * k + 2 + 5 / 8)
  set R := θs - sc k * (2 * k + 2 + 3 / 8)
  have hLR : L ≤ R := by
    have := hσ.le; simp only [L, R]; nlinarith
  set G : ℝ → ℝ := fun v => Bc (M * v) ^ 2 with hG
  set C1 := a / Zn (gt a K) * (hlo * (A * sc k)) * exp (-(2 * k + 3)) * (9 / 16 * (49 / 256))
  have hC1 : 0 ≤ C1 := by
    have : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    have := hσ.le
    positivity
  have hpt : ∀ t ∈ Ioc L R, C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) ≤ F t := by
    intro t ht
    have hx1 : 2 * k + 2 + 3 / 8 ≤ (θs - t) / sc k := by
      rw [le_div_iff₀ hσ]; simp only [R] at ht; linarith [ht.2]
    have hx2 : (θs - t) / sc k < 2 * k + 2 + 5 / 8 := by
      rw [div_lt_iff₀ hσ]; simp only [L] at ht; linarith [ht.1]
    have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    set u := (θs - t) / sc k - 2 * ((k + 1 : ℕ) : ℝ) with hu
    have hu1 : 3 / 8 ≤ u := by rw [hu, hk1]; linarith
    have hu2 : u < 5 / 8 := by rw [hu, hk1]; linarith
    have hact : Act θs sc k t := by
      unfold Act
      constructor
      · rw [← lt_div_iff₀' hσ]; linarith
      · rw [← div_lt_iff₀' hσ]; linarith
    have hGe : G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) = Bc (M * u) ^ 2 := by
      simp only [hG, hu]; congr 3; field_simp; ring
    rw [hGe, hFe]
    have he1 : (θs + sc k * c - t) / sc k = (θs - t) / sc k + c := by field_simp; ring
    have hexp : exp (-(2 * k + 3)) ≤ 1 / cosh ((θs + sc k * c - t) / sc k) := by
      refine le_trans ?_ (sech_ge _)
      apply exp_le_exp.2
      rw [he1]
      have : |(θs - t) / sc k + c| ≤ 2 * k + 3 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    have hen1 : 9 / 16 ≤ env u := by
      have := env_ge (x := u) (r := 1 / 2) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      norm_num at this ⊢; linarith
    have hen2 : 49 / 256 ≤ env (u + c) := by
      have := env_ge (x := u + c) (r := 3 / 4) (by norm_num) (by rw [abs_le]; constructor <;> linarith)
      norm_num at this ⊢; linarith
    have hh := hlo_le t hact
    have hZa : 0 ≤ a / Zn (gt a K) := div_nonneg ha hZ.le
    have hAσ : 0 ≤ A * sc k := mul_nonneg hA hσ.le
    simp only [C1]
    have hB := sq_nonneg (Bc (M * u))
    have s1 : a / Zn (gt a K) * (hlo * (A * sc k)) ≤ a / Zn (gt a K) * (h t * (A * sc k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hAσ) hZa
    have s2 : (9 / 16 : ℝ) * (49 / 256) ≤ env u * env (u + c) :=
      mul_le_mul hen1 hen2 (by norm_num) (by linarith)
    have s0 : 0 ≤ a / Zn (gt a K) * (hlo * (A * sc k)) := mul_nonneg hZa (mul_nonneg hhlo hAσ)
    have s3 := mul_le_mul s1 hexp (exp_pos _).le (s0.trans s1)
    have s4 := mul_le_mul s3 s2 (by norm_num) (mul_nonneg (s0.trans s1) (sech_pos _).le)
    exact mul_le_mul_of_nonneg_right s4 hB
  have h1 : ∫ t in Ioc L R, F t ≤ ∫ t, F t :=
    setIntegral_le_integral hFi (Eventually.of_forall hF0)
  have hGc : Continuous G := (Bc_cont.comp (continuous_const.mul continuous_id)).pow 2
  have hGi : IntegrableOn (fun t => C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k))
      (Ioc L R) := by
    refine Continuous.integrableOn_Ioc ?_
    exact continuous_const.mul (hGc.comp (continuous_const.sub (continuous_id.div_const _)))
  have h2 := setIntegral_mono_on hGi hFi.integrableOn measurableSet_Ioc hpt
  have h3 : ∫ t in Ioc L R, C1 * G ((θs / sc k - 2 * ((k + 1 : ℕ) : ℝ)) - t / sc k) =
      C1 * (sc k * ∫ v in (3 / 8 : ℝ)..(5 / 8), G v) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hLR,
      intervalIntegral.integral_comp_sub_div (f := G) hσ.ne', smul_eq_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
    have ea : θs / sc k - 2 * ((k + 1 : ℕ) : ℝ) - R / sc k = 3 / 8 := by
      simp only [R]; rw [hk1]; field_simp; ring
    have eb : θs / sc k - 2 * ((k + 1 : ℕ) : ℝ) - L / sc k = 5 / 8 := by
      simp only [L]; rw [hk1]; field_simp; ring
    rw [ea, eb]
  have h4 := int_comb hM8
  unfold Pi
  have hgoal : (∫ t, F t) = ∫ t, gk h A K θs sc k t * (a / Zn (gt a K) *
      (1 / cosh ((θs + sc k * c - t) / sc k) * tp K (k + 1) ((θs + sc k * c - t) / sc k))) := rfl
  rw [← hgoal]
  have h5 : C1 * (sc k * (1 / 64)) ≤ C1 * (sc k * ∫ v in (3 / 8 : ℝ)..(5 / 8), G v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hσ.le) hC1
  have h6 : a * A * hlo * sc k ^ 2 * exp (-(2 * k + 3)) * (441 / 262144) / Zn (gt a K) =
      C1 * (sc k * (1 / 64)) := by
    simp only [C1]; field_simp; ring
  rw [h6]
  linarith

omit hhi_le in
include hς hA ha hh0 in
lemma Z0_nonneg (y : ℝ) : 0 ≤ Z0 h A K θs a sc k y := by
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  apply integral_nonneg
  intro t
  have := Wk_nonneg (K := K) (θs := θs) hς hA k t
  have := hh0 t
  have := sech_pos ((y - t) / sc k)
  unfold gk
  positivity

include hς hA ha hhc hh0 hhi_le in
lemma Z0_le (y : ℝ) (hy : |y - θs| ≤ sc k / 8) :
    Z0 h A K θs a sc k y ≤ hhi * (A * sc k) * (2 * exp (-(2 * k + 2)) / Zn (gt a K)) * sc k := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hc1 : Continuous (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    have : Continuous (fun t => (y - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hb := gk_ind (K := K) hς hA hh0 hhi_le (2 * exp (-(2 * k + 2)) / Zn (gt a K))
    (by positivity) (fun t => 1 / cosh ((y - t) / sc k) / Zn (gt a K)) (fun t hW => by
      have hmem := e_mem hς hW hy
      rw [abs_of_nonneg (div_nonneg (sech_pos _).le hZ.le)]
      apply div_le_div_of_nonneg_right _ hZ.le
      refine (sech_le _).trans ?_
      have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [hk1] at hmem
      have : 2 * k + 2 ≤ |(y - t) / sc k| := le_trans (by linarith [hmem.1]) (le_abs_self _)
      have := exp_le_exp.2 (show -|(y - t) / sc k| ≤ -(2 * k + 2) by linarith)
      linarith)
  have := int_le_of_ind ((gk_cont hς hhc).mul hc1) (by nlinarith) hb
  unfold Z0
  refine this.trans (le_of_eq ?_)
  ring

include hς hA ha hhc hh0 hhi_le in
lemma Z0_var (y y' : ℝ) (hy : |y - θs| ≤ sc k / 8) (hy' : |y' - θs| ≤ sc k / 8) (hyy : y ≤ y') :
    |Z0 h A K θs a sc k y' - Z0 h A K θs a sc k y| ≤
      hhi * (A * sc k) * (2 * exp (-(2 * k + 2)) * ((y' - y) / sc k) / Zn (gt a K)) * sc k := by
  have hσ := hς k
  have hZ : 0 < Zn (gt a K) := Zn_pos gt_cont (gt_nonneg ha) (gt_le ha)
  have hcy : ∀ z : ℝ, Continuous (fun t => 1 / cosh ((z - t) / sc k) / Zn (gt a K)) := by
    intro z
    have : Continuous (fun t => (z - t) / sc k) := (continuous_const.sub continuous_id).div_const _
    exact (continuous_const.div (continuous_cosh.comp this) (fun t => (cosh_pos _).ne')).div_const _
  have hd : Z0 h A K θs a sc k y' - Z0 h A K θs a sc k y = ∫ t, gk h A K θs sc k t *
      (1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K)) := by
    unfold Z0
    rw [← integral_sub (gkw_int hς hA hhc hh0 hhi_le _ (hcy y') _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _)) (gkw_int hς hA hhc hh0 hhi_le _ (hcy y) _ (one_div_pos.2 hZ).le
      (fun t => sech_div_le hZ _))]
    congr 1; funext t; ring
  have hC : 0 ≤ 2 * exp (-(2 * k + 2)) * ((y' - y) / sc k) / Zn (gt a K) := by
    have : 0 ≤ (y' - y) / sc k := div_nonneg (by linarith) hσ.le
    positivity
  have hb := gk_ind (K := K) hς hA hh0 hhi_le _ hC
    (fun t => 1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K))
    (fun t hW => by
      have hm := e_mem hς hW hy
      have hm' := e_mem hς hW hy'
      have hk1 : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [hk1] at hm hm'
      have hle : (y - t) / sc k ≤ (y' - t) / sc k := div_le_div_of_nonneg_right (by linarith) hσ.le
      have hl := sech_lip (E := 2 * k + 2) (by positivity) (by linarith [hm.1]) hle
      rw [show 1 / cosh ((y' - t) / sc k) / Zn (gt a K) - 1 / cosh ((y - t) / sc k) / Zn (gt a K) =
        (1 / cosh ((y' - t) / sc k) - 1 / cosh ((y - t) / sc k)) / Zn (gt a K) by ring,
        abs_div, abs_of_pos hZ]
      apply div_le_div_of_nonneg_right _ hZ.le
      refine hl.trans (le_of_eq ?_)
      rw [show (y' - t) / sc k - (y - t) / sc k = (y' - y) / sc k by ring])
  rw [hd]
  exact int_abs_le_of_ind ((gk_cont hς hhc).mul ((hcy y').sub (hcy y))) (by nlinarith) hb |>.trans
    (le_of_eq (by ring))

end hyps

end wig

end

end ReputationExit.CF


/-!
# CF3: estimates for the smooth part of the signed posterior mass.

For a symmetric noise density `q` with `c1 e^{-|e|} ≤ q ≤ c2 e^{-|e|}` and a bounded prior
component `h` which is `η`-Lipschitz on `[θs - R, θs + R]`, we bound
* the value `D_h(y, θ) ≈ h(θ) ς (1 - 2θ)` at the cutoff `θ = Q(e)`, `y = Q(e) + ς e`;
* the variation of `D_h` between neighbouring signals;
* the location of the cutoff near `θ = 1/2`.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

section noise
variable {q : ℝ → ℝ} {c1 c2 : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hqlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hqhi : ∀ e, q e ≤ c2 * exp (-|e|))
  (hsym : ∀ e, q (-e) = q e)

include hqi hq1 hsym in
lemma Qc_zero : Qc q 0 = 1 / 2 := by
  have h1 : ∫ x in Iic (0 : ℝ), q x = ∫ x in Ioi (0 : ℝ), q x := by
    have := integral_comp_neg_Iic (0 : ℝ) q
    simp only [neg_zero, hsym] at this
    exact this
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ)) hqi.integrableOn hqi.integrableOn
  rw [hq1, ← h1] at h2
  unfold Qc; linarith

include hqi hqhi in
lemma Qc_tail_neg {E : ℝ} (hE : 0 ≤ E) : Qc q (-E) ≤ c2 * exp (-E) := by
  unfold Qc
  have hb : ∀ x ∈ Iic (-E), q x ≤ c2 * exp x := by
    intro x hx
    have hx0 : x ≤ 0 := le_trans (mem_Iic.1 hx) (by linarith)
    have := hqhi x
    rwa [abs_of_nonpos hx0, neg_neg] at this
  have := setIntegral_mono_on hqi.integrableOn ((integrableOn_exp_Iic (-E)).const_mul c2)
    measurableSet_Iic hb
  rw [integral_const_mul, integral_exp_Iic] at this
  exact this

include hqi hq1 hqhi in
lemma one_sub_Qc_le {E : ℝ} (hE : 0 ≤ E) : 1 - Qc q E ≤ c2 * exp (-E) := by
  have h2 := intervalIntegral.integral_Iic_add_Ioi (b := E) hqi.integrableOn hqi.integrableOn
  rw [hq1] at h2
  have hb : ∀ x ∈ Ioi E, q x ≤ c2 * exp (-x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hE (le_of_lt (mem_Ioi.1 hx))
    have := hqhi x
    rwa [abs_of_nonneg hx0] at this
  have := setIntegral_mono_on hqi.integrableOn ((integrableOn_exp_neg_Ioi E).const_mul c2)
    measurableSet_Ioi hb
  rw [integral_const_mul, integral_exp_neg_Ioi] at this
  unfold Qc; linarith

include hqi in
lemma Qc_sub {e e' : ℝ} (hee : e ≤ e') : Qc q e' - Qc q e = ∫ u in Ioc e e', q u := by
  unfold Qc
  rw [← Iic_union_Ioc_eq_Iic hee, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    hqi.integrableOn hqi.integrableOn]
  ring

include hqi hqlo in
lemma Qc_sub_ge (hc1 : 0 ≤ c1) {e e' : ℝ} (hee : e ≤ e') (h1 : -1 ≤ e) (h2 : e' ≤ 1) :
    c1 * exp (-1) * (e' - e) ≤ Qc q e' - Qc q e := by
  rw [Qc_sub hqi hee]
  have hb : ∀ u ∈ Ioc e e', c1 * exp (-1) ≤ q u := by
    intro u hu
    refine le_trans ?_ (hqlo u)
    apply mul_le_mul_of_nonneg_left _ hc1
    apply exp_le_exp.2
    have : |u| ≤ 1 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  have := setIntegral_mono_on (integrableOn_const (μ := volume) (s := Ioc e e')
    (C := c1 * exp (-1)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    hqi.integrableOn measurableSet_Ioc hb
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hee, smul_eq_mul] at this
  linarith

include hqi hq0 hq1 hqlo hsym in
/-- Location of the cutoff below the median. -/
lemma cutoff_below {ς δ e : ℝ} (hc1 : 0 ≤ c1) (hς : 0 < ς) (hςc : ς ≤ c1 * exp (-1)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he : yy q ς e = 1 / 2 - ς * δ) :
    e ≤ 0 ∧ -e ≤ δ ∧ ς * δ / 2 ≤ 1 / 2 - Qc q e := by
  have hQ0 := Qc_zero hqi hq1 hsym
  have hmono := Qc_mono hqi hq0
  have he0 : e ≤ 0 := by
    by_contra hpos; push_neg at hpos
    have := hmono hpos.le
    unfold yy at he
    nlinarith
  have hQe : Qc q e ≤ 1 / 2 := hQ0 ▸ hmono he0
  unfold yy at he
  have hle : -e ≤ δ := by nlinarith
  have hge := Qc_sub_ge hqi hqlo hc1 he0 (by linarith) (by norm_num)
  rw [hQ0] at hge
  refine ⟨he0, hle, ?_⟩
  have hc : 0 ≤ c1 * exp (-1) := le_trans hς.le hςc
  nlinarith

include hqi hq0 hq1 hqlo hsym in
/-- Location of the cutoff above the median. -/
lemma cutoff_above {ς δ e : ℝ} (hc1 : 0 ≤ c1) (hς : 0 < ς) (hςc : ς ≤ c1 * exp (-1)) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he : yy q ς e = 1 / 2 + ς * δ) :
    0 ≤ e ∧ e ≤ δ ∧ ς * δ / 2 ≤ Qc q e - 1 / 2 := by
  have hQ0 := Qc_zero hqi hq1 hsym
  have hmono := Qc_mono hqi hq0
  have he0 : 0 ≤ e := by
    by_contra hneg; push_neg at hneg
    have := hmono hneg.le
    unfold yy at he
    nlinarith
  have hQe : 1 / 2 ≤ Qc q e := hQ0 ▸ hmono he0
  unfold yy at he
  have hle : e ≤ δ := by nlinarith
  have hge := Qc_sub_ge hqi hqlo hc1 he0 (by norm_num) (by linarith)
  rw [hQ0] at hge
  refine ⟨he0, hle, ?_⟩
  have hc : 0 ≤ c1 * exp (-1) := le_trans hς.le hςc
  nlinarith

end noise

section base
variable {q : ℝ → ℝ} {ς c2 : ℝ} (hqc : Continuous q) (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hς : 0 < ς) (hqhi : ∀ e, q e ≤ c2 * exp (-|e|))

include hqc hqi hq0 hq1 hς hqhi in
/-- Integral bound from `|g t| ≤ η |t - θ| + B1·1_{t ≤ a} + B1·1_{t > b}`. -/
lemma int_pw_bound2 {g : ℝ → ℝ} (hgc : Continuous g) (y θ a b η B1 : ℝ) (hη : 0 ≤ η)
    (hB1 : 0 ≤ B1)
    (hg : ∀ t, |g t| ≤ η * |t - θ| + B1 * (Iic a).indicator 1 t + B1 * (Ioi b).indicator 1 t) :
    ∫ t, |g t| * q ((y - t) / ς) ≤
      η * (8 * (c2 * exp (|y - θ| / ς)) * ς ^ 2) + B1 * (ς * (1 - Qc q ((y - a) / ς))) +
        B1 * (ς * Qc q ((y - b) / ς)) := by
  have hc2 : 0 ≤ c2 := by
    have := (hq0 0).trans (hqhi 0); nlinarith [exp_pos (-|(0 : ℝ)|)]
  have hQ := qs_int hqc hqi hς y
  have hwc : Continuous (fun t => q ((y - t) / ς)) :=
    hqc.comp ((continuous_const.sub continuous_id).div_const ς)
  have hwb : ∀ t, q ((y - t) / ς) ≤ c2 * exp (|y - θ| / ς) * exp (-((1 / ς) * |t - θ|)) := by
    intro t
    refine (hqhi _).trans ?_
    rw [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hc2
    apply exp_le_exp.2
    rw [abs_div, abs_of_pos hς]
    have : |t - θ| ≤ |y - t| + |y - θ| := by
      calc |t - θ| = |(y - θ) - (y - t)| := by ring_nf
        _ ≤ |y - θ| + |y - t| := abs_sub _ _
        _ = _ := by ring
    have h1 : (1 / ς) * |t - θ| ≤ |y - t| / ς + |y - θ| / ς := by
      rw [one_div_mul_eq_div, ← add_div]
      exact div_le_div_of_nonneg_right this hς.le
    linarith
  obtain ⟨hdi, hdv⟩ := int_absw (w := fun t => q ((y - t) / ς)) (K0 := c2 * exp (|y - θ| / ς))
    (a := 1 / ς) (θ := θ) (one_div_pos.2 hς) (by positivity) hwc (fun t => hq0 _) hwb
  have hA : Integrable (fun t => (Iic a).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Iic
  have hB : Integrable (fun t => (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    hQ.indicator measurableSet_Ioi
  have hR : Integrable (fun t => η * (|t - θ| * q ((y - t) / ς)) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) :=
    ((hdi.const_mul η).add (hA.const_mul B1)).add (hB.const_mul B1)
  have hle : ∀ t, |g t| * q ((y - t) / ς) ≤ η * (|t - θ| * q ((y - t) / ς)) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t := by
    intro t
    have h1 := mul_le_mul_of_nonneg_right (hg t) (hq0 ((y - t) / ς))
    have e1 : (Iic a).indicator (fun t => q ((y - t) / ς)) t =
        (Iic a).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Iic a
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    have e2 : (Ioi b).indicator (fun t => q ((y - t) / ς)) t =
        (Ioi b).indicator 1 t * q ((y - t) / ς) := by
      by_cases ht : t ∈ Ioi b
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
    rw [e1, e2]; nlinarith
  have hgi : Integrable (fun t => |g t| * q ((y - t) / ς)) := by
    refine hR.mono' ((hgc.abs.mul hwc).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hq0 _))]
    exact hle t
  calc ∫ t, |g t| * q ((y - t) / ς) ≤ ∫ t, (η * (|t - θ| * q ((y - t) / ς)) +
      B1 * (Iic a).indicator (fun t => q ((y - t) / ς)) t +
      B1 * (Ioi b).indicator (fun t => q ((y - t) / ς)) t) := integral_mono hgi hR hle
    _ = η * (∫ t, |t - θ| * q ((y - t) / ς)) + B1 * (ς * (1 - Qc q ((y - a) / ς))) +
        B1 * (ς * Qc q ((y - b) / ς)) := by
      rw [integral_add (by exact (hdi.const_mul η).add (hA.const_mul B1))
          (by exact hB.const_mul B1),
        integral_add (by exact hdi.const_mul η) (by exact hA.const_mul B1), integral_const_mul,
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_indicator measurableSet_Ioi,
        int_qs_Iic hqc hqi hq0 hq1 hς y a, int_qs_Ioi hqc hqi hq0 hq1 hς y b]
    _ ≤ _ := by
      have : η * (∫ t, |t - θ| * q ((y - t) / ς)) ≤
          η * (8 * (c2 * exp (|y - θ| / ς)) * ς ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hη
        refine hdv.trans (le_of_eq ?_)
        field_simp
      linarith

variable {h : ℝ → ℝ} {Hm θs R η : ℝ} (hhc : Continuous h) (hHm : ∀ t, |h t| ≤ Hm) (hη : 0 ≤ η)
  (hlip : ∀ t t', t ∈ Icc (θs - R) (θs + R) → t' ∈ Icc (θs - R) (θs + R) →
    |h t - h t'| ≤ η * |t - t'|)

include hqc hqi hq0 hq1 hς hqhi hhc hHm hη hlip in
/-- Value of the smooth part at a cutoff. -/
lemma base_value (y θ : ℝ) (hθ : θ ∈ Icc (θs - R) (θs + R)) :
    |DD h q ς y θ - h θ * (ς * (1 - 2 * Qc q ((y - θ) / ς)))| ≤
      η * (8 * (c2 * exp (|y - θ| / ς)) * ς ^ 2) +
        2 * Hm * (ς * (1 - Qc q ((y - (θs - R)) / ς))) +
        2 * Hm * (ς * Qc q ((y - (θs + R)) / ς)) := by
  have hHm0 : 0 ≤ Hm := (abs_nonneg _).trans (hHm 0)
  refine (DD_value hqc hqi hq0 hq1 hς hhc hHm y θ).trans ?_
  apply int_pw_bound2 hqc hqi hq0 hq1 hς hqhi (g := fun t => h t - h θ) (hhc.sub continuous_const) y θ _ _ η (2 * Hm) hη
    (by linarith)
  intro t
  by_cases h1 : t ∈ Iic (θs - R)
  · rw [indicator_of_mem h1]
    have := abs_sub (h t) (h θ)
    have := hHm t; have := hHm θ
    have : 0 ≤ (Ioi (θs + R)).indicator (1 : ℝ → ℝ) t := indicator_nonneg (fun _ _ => zero_le_one) t
    have : 0 ≤ η * |t - θ| := mul_nonneg hη (abs_nonneg _)
    simp only [Pi.one_apply]; nlinarith
  by_cases h2 : t ∈ Ioi (θs + R)
  · rw [indicator_of_mem h2]
    have := abs_sub (h t) (h θ)
    have := hHm t; have := hHm θ
    have : 0 ≤ (Iic (θs - R)).indicator (1 : ℝ → ℝ) t := indicator_nonneg (fun _ _ => zero_le_one) t
    have : 0 ≤ η * |t - θ| := mul_nonneg hη (abs_nonneg _)
    simp only [Pi.one_apply]; nlinarith
  rw [indicator_of_notMem h1, indicator_of_notMem h2]
  simp only [mem_Iic, mem_Ioi, not_le, not_lt] at h1 h2
  have := hlip t θ ⟨h1.le, h2⟩ hθ
  linarith

include hqc hqi hq0 hq1 hς hhc hHm hη hlip in
/-- Variation of the smooth part between neighbouring signals. -/
lemma base_var (y Δ θ θ' Fl : ℝ) (hΔ : 0 ≤ Δ) (hθ' : θ' ≤ θ + Δ)
    (hFl : ∀ t ∈ Ioc θ' (θ + Δ), |h t| ≤ Fl) :
    |DD h q ς (y + Δ) θ' - DD h q ς y θ| ≤
      3 * (η * Δ * ς + 2 * Hm * (ς * (1 - Qc q ((y - (θs - R)) / ς))) +
        2 * Hm * (ς * Qc q ((y - (θs + R - Δ)) / ς))) +
      2 * (Fl * (ς * (Qc q ((y + Δ - θ') / ς) - Qc q ((y - θ) / ς)))) := by
  have hHm0 : 0 ≤ Hm := (abs_nonneg _).trans (hHm 0)
  refine (DD_var hqc hqi hq0 hς hhc hHm y Δ θ θ' Fl hθ' hFl).trans ?_
  have hg := int_pw_bound hqc hqi hq0 hq1 hς
    (g := fun t => h (t + Δ) - h t) ((hhc.comp (continuous_id.add continuous_const)).sub hhc)
    y (θs - R) (θs + R - Δ) (η * Δ) (2 * Hm) (by linarith) (by
      intro t
      have hηΔ : 0 ≤ η * Δ := mul_nonneg hη hΔ
      by_cases h1 : t ∈ Iic (θs - R)
      · rw [indicator_of_mem h1]
        have := abs_sub (h (t + Δ)) (h t)
        have := hHm t; have := hHm (t + Δ)
        have : 0 ≤ (Ioi (θs + R - Δ)).indicator (1 : ℝ → ℝ) t :=
          indicator_nonneg (fun _ _ => zero_le_one) t
        simp only [Pi.one_apply]; nlinarith
      by_cases h2 : t ∈ Ioi (θs + R - Δ)
      · rw [indicator_of_mem h2]
        have := abs_sub (h (t + Δ)) (h t)
        have := hHm t; have := hHm (t + Δ)
        have : 0 ≤ (Iic (θs - R)).indicator (1 : ℝ → ℝ) t :=
          indicator_nonneg (fun _ _ => zero_le_one) t
        simp only [Pi.one_apply]; nlinarith
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
      simp only [mem_Iic, mem_Ioi, not_le, not_lt] at h1 h2
      have := hlip (t + Δ) t ⟨by linarith, by linarith⟩ ⟨h1.le, by linarith⟩
      rw [show t + Δ - t = Δ by ring, abs_of_nonneg hΔ] at this
      linarith)
  have : (η * Δ) * ς = η * Δ * ς := rfl
  linarith

end base

end

end ReputationExit.CF


/-!
# CF4: the remaining wiggles, and the discrete sign-change lemma.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

section rest
variable {A K θs mu : ℝ} {sc : ℕ → ℝ} (hς : ∀ k, 0 < sc k)
  (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hA : 0 ≤ A)
include hς hsep

lemma sc_anti {i j : ℕ} (hij : i ≤ j) : sc j ≤ sc i := by
  induction hij with
  | refl => exact le_rfl
  | @step n _ ih =>
    have h := hsep n
    have := hς (n + 1)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

include hA in
/-- The other wiggles of the same side, seen from scale `m+1`. -/
lemma WW_sub_le (m : ℕ) (t : ℝ) :
    |WW A K θs sc t - Wk A K θs sc (m + 1) t| ≤
      A * sc (m + 2) + A * sc 0 * (Iic (θs - sc m * (2 * m + 2))).indicator 1 t := by
  have hind : 0 ≤ (Iic (θs - sc m * (2 * m + 2))).indicator (1 : ℝ → ℝ) t :=
    indicator_nonneg (fun _ _ => zero_le_one) t
  have h0 : 0 ≤ A * sc (m + 2) := mul_nonneg hA (hς _).le
  have h00 : 0 ≤ A * sc 0 := mul_nonneg hA (hς _).le
  by_cases hex : ∃ j, Act θs sc j t
  · obtain ⟨j, hj⟩ := hex
    rw [WW_eq hς hsep hj]
    rcases lt_trichotomy j (m + 1) with hlt | heq | hgt
    · have hk : ¬ Act θs sc (m + 1) t := fun hk => by
        have := act_unique hς hsep hj hk; omega
      rw [Wk_zero hς hk, sub_zero, abs_of_nonneg (Wk_nonneg hς hA j t)]
      have hjm : j ≤ m := by omega
      have hpos : sc m * (2 * m + 2) ≤ sc j * (2 * j + 2) := by
        rcases eq_or_lt_of_le hjm with h | h
        · subst h; exact le_rfl
        · have := low_ge hς hsep h
          have : (0 : ℝ) ≤ sc m := (hς m).le
          nlinarith
      have hmem : t ∈ Iic (θs - sc m * (2 * m + 2)) := by
        simp only [mem_Iic]; unfold Act at hj; linarith [hj.1]
      rw [indicator_of_mem hmem]
      have := Wk_le hς hA (K := K) (θs := θs) j t
      have := mul_le_mul_of_nonneg_left (ς_le hς hsep j) hA
      simp only [Pi.one_apply]; nlinarith
    · subst heq; simp only [sub_self, abs_zero]; positivity
    · have hk : ¬ Act θs sc (m + 1) t := fun hk => by
        have := act_unique hς hsep hj hk; omega
      rw [Wk_zero hς hk, sub_zero, abs_of_nonneg (Wk_nonneg hς hA j t)]
      have := Wk_le hς hA (K := K) (θs := θs) j t
      have := mul_le_mul_of_nonneg_left (sc_anti hς hsep (show m + 2 ≤ j by omega)) hA
      nlinarith
  · push_neg at hex
    rw [WW_zero hς hsep hex, Wk_zero hς (hex _), sub_zero, abs_zero]
    positivity

include hA in
/-- The mirror wiggles live to the right of `2μ - θs`. -/
lemma WW_mirror_le (t : ℝ) :
    |WW A K θs sc (2 * mu - t)| ≤ A * sc 0 * (Ioi (2 * mu - θs)).indicator 1 t := by
  rw [abs_of_nonneg (WW_nonneg hς hsep hA _)]
  by_cases hex : ∃ j, Act θs sc j (2 * mu - t)
  · obtain ⟨j, hj⟩ := hex
    have hmem : t ∈ Ioi (2 * mu - θs) := by
      simp only [mem_Ioi]; unfold Act at hj
      have := hς j
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [hj.1]
    rw [indicator_of_mem hmem]
    simp only [Pi.one_apply, mul_one]
    exact WW_le hς hsep hA _
  · push_neg at hex
    rw [WW_zero hς hsep hex]
    exact mul_nonneg (mul_nonneg hA (hς 0).le) (indicator_nonneg (fun _ _ => zero_le_one) t)

include hA in
lemma Wt_sub_le (m : ℕ) (t : ℝ) :
    |Wt A K θs mu sc t - Wk A K θs sc (m + 1) t| ≤
      A * sc (m + 2) + A * sc 0 * (Iic (θs - sc m * (2 * m + 2))).indicator 1 t +
        A * sc 0 * (Ioi (2 * mu - θs)).indicator 1 t := by
  unfold Wt
  have h1 := WW_sub_le hς hsep hA (K := K) (θs := θs) m t
  have h2 := WW_mirror_le hς hsep hA (K := K) (θs := θs) (mu := mu) t
  calc |WW A K θs sc t + WW A K θs sc (2 * mu - t) - Wk A K θs sc (m + 1) t|
      = |(WW A K θs sc t - Wk A K θs sc (m + 1) t) + WW A K θs sc (2 * mu - t)| := by ring_nf
    _ ≤ |WW A K θs sc t - Wk A K θs sc (m + 1) t| + |WW A K θs sc (2 * mu - t)| := abs_add_le _ _
    _ ≤ _ := by linarith

end rest

/-- Discrete sign changes: a slowly varying `S` crossing from `≥ 0` to `< 0` on the odd lattice,
plus a bump `P` vanishing at odd and exceeding `3v` at even points, produces `+, -, +`. -/
lemma lattice_signs (S P : ℕ → ℝ) (L : ℕ) (v G : ℝ)
    (hPo : ∀ i ≤ L, P (2 * i + 1) = 0) (hPe : ∀ i ≤ L + 1, G ≤ P (2 * i))
    (hvar : ∀ i < 2 * L + 2, |S (i + 1) - S i| ≤ v) (hG : 3 * v < G)
    (h1 : 0 ≤ S 1) (h2 : S (2 * L + 1) < 0) :
    ∃ i, 1 ≤ i ∧ i ≤ L ∧ 0 < S (2 * i) + P (2 * i) ∧ S (2 * i + 1) + P (2 * i + 1) < 0 ∧
      0 < S (2 * i + 2) + P (2 * i + 2) := by
  classical
  have hex : ∃ n, S (2 * n + 1) < 0 := ⟨L, h2⟩
  set n0 := Nat.find hex with hn0
  have hn0s : S (2 * n0 + 1) < 0 := Nat.find_spec hex
  have hn0L : n0 ≤ L := Nat.find_min' hex h2
  have hn0p : n0 ≠ 0 := by
    intro h0; rw [h0] at hn0s; simp at hn0s; linarith
  obtain ⟨j, hj⟩ : ∃ j, n0 = j + 1 := ⟨n0 - 1, by omega⟩
  have hprev : 0 ≤ S (2 * j + 1) := by
    have := Nat.find_min hex (show j < n0 by omega)
    push_neg at this; exact this
  have hv0 : 0 ≤ v := (abs_nonneg _).trans (hvar 0 (by omega))
  have v1 := abs_le.1 (hvar (2 * j + 1) (by omega))
  have v2 := abs_le.1 (hvar (2 * j + 2) (by omega))
  have v3 := abs_le.1 (hvar (2 * j + 3) (by omega))
  rw [hj] at hn0s hn0L
  refine ⟨j + 1, by omega, hn0L, ?_, ?_, ?_⟩
  · have := hPe (j + 1) (by omega)
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at this
    linarith
  · rw [hPo (j + 1) hn0L, add_zero]; exact hn0s
  · have := hPe (j + 2) (by omega)
    rw [show 2 * (j + 1) + 2 = 2 * j + 3 + 1 by ring]
    rw [show 2 * (j + 2) = 2 * j + 3 + 1 by ring] at this
    rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring] at hn0s
    have e1 : 2 * j + 1 + 1 = 2 * j + 2 := by ring
    have e2 : 2 * j + 2 + 1 = 2 * j + 3 := by ring
    rw [e1] at v1; rw [e2] at v2
    linarith

end

end ReputationExit.CF


/-!
# CF5: failure of the crossing property at the resonant noise level.

For the wiggled prior `pr h A K (1/2) μ sc` and the tail comb noise `qtail a K`, at the noise level
`ς = sc (m+1)` the signed posterior mass `D(e) = D_p(yy(e), Q(e))` changes sign three times.
-/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

lemma qtail_cont {a K : ℝ} : Continuous (qtail a K) :=
  continuous_iff_continuousAt.2 fun e => (qtail_hasDerivAt (a := a) (K := K) e).continuousAt

section near
variable {q : ℝ → ℝ} {c1 : ℝ} (hqi : Integrable q) (hq0 : ∀ e, 0 ≤ q e)
  (hq1 : ∫ e, q e = 1) (hqlo : ∀ e, c1 * exp (-|e|) ≤ q e) (hsym : ∀ e, q (-e) = q e)

include hqi hq0 hq1 hqlo hsym in
/-- A signal within `ς δ0` of `1/2` has its cutoff within `ς δ0` of `1/2`. -/
lemma cutoff_near (hc1 : 0 ≤ c1) {ς δ0 e : ℝ} (hς : 0 < ς) (hςc : ς ≤ c1 * exp (-1))
    (hδ0 : δ0 ≤ 1) (he : |yy q ς e - 1 / 2| ≤ ς * δ0) :
    |e| ≤ δ0 ∧ |Qc q e - 1 / 2| ≤ ς * δ0 := by
  rcases le_total (yy q ς e) (1 / 2) with hle | hge
  · set δ := (1 / 2 - yy q ς e) / ς with hδ
    have hδ0' : 0 ≤ δ := div_nonneg (by linarith) hς.le
    have hδle : δ ≤ δ0 := by
      rw [hδ, div_le_iff₀ hς]; rw [abs_le] at he; linarith [he.1]
    have hyδ : yy q ς e = 1 / 2 - ς * δ := by rw [hδ]; field_simp; ring
    obtain ⟨h1, h2, h3⟩ := cutoff_below hqi hq0 hq1 hqlo hsym hc1 hς hςc hδ0' (hδle.trans hδ0) hyδ
    unfold yy at hyδ
    refine ⟨by rw [abs_of_nonpos h1]; linarith, ?_⟩
    rw [abs_le]; constructor <;> nlinarith [hς.le]
  · set δ := (yy q ς e - 1 / 2) / ς with hδ
    have hδ0' : 0 ≤ δ := div_nonneg (by linarith) hς.le
    have hδle : δ ≤ δ0 := by
      rw [hδ, div_le_iff₀ hς]; rw [abs_le] at he; linarith [he.2]
    have hyδ : yy q ς e = 1 / 2 + ς * δ := by rw [hδ]; field_simp; ring
    obtain ⟨h1, h2, h3⟩ := cutoff_above hqi hq0 hq1 hqlo hsym hc1 hς hςc hδ0' (hδle.trans hδ0) hyδ
    unfold yy at hyδ
    refine ⟨by rw [abs_of_nonneg h1]; linarith, ?_⟩
    rw [abs_le]; constructor <;> nlinarith [hς.le]

end near

section setting
variable {a K A mu : ℝ} {sc : ℕ → ℝ} {h : ℝ → ℝ} {Hm : ℝ}
  (ha : 0 ≤ a) (hA : 0 ≤ A) (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
  (hhc : Continuous h) (hh0 : ∀ t, 0 ≤ h t) (hHm : ∀ t, h t ≤ Hm)

include ha hA hς hsep hhc hh0 hHm in
/-- Decomposition of the signed mass of the wiggled prior near `1/2`. -/
lemma decomp (m : ℕ) (hZp : 0 < Zp h A K (1 / 2) mu sc) (y θ : ℝ)
    (hy : |y - 1 / 2| ≤ sc (m + 1) / 8) (hθ : 1 / 2 - sc (m + 1) * 2 ≤ θ) :
    DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1)) y θ =
      (DD h (qtail a K) (sc (m + 1)) y θ + Z0 h A K (1 / 2) a sc (m + 1) y +
        Pi h A K (1 / 2) a sc (m + 1) y +
        DD (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t))
          (qtail a K) (sc (m + 1)) y θ) / Zp h A K (1 / 2) mu sc := by
  have hσ := hς (m + 1)
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha
  have hHm' : ∀ t, |h t| ≤ Hm := fun t => by rw [abs_of_nonneg (hh0 t)]; exact hHm t
  have hWkc : Continuous (Wk A K (1 / 2) sc (m + 1)) := Wk_cont hς (m + 1)
  have hWtc : Continuous (Wt A K (1 / 2) mu sc) := Wt_cont hς hsep hA
  have hgkb : ∀ t, |gk h A K (1 / 2) sc (m + 1) t| ≤ Hm * (A * sc (m + 1)) := by
    intro t; unfold gk
    rw [abs_mul, abs_of_nonneg (hh0 t), abs_of_nonneg (Wk_nonneg hς hA _ _)]
    exact mul_le_mul (hHm t) (Wk_le hς hA _ _) (Wk_nonneg hς hA _ _) ((hh0 t).trans (hHm t))
  have hrb : ∀ t, |h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t)| ≤
      Hm * (2 * (A * sc 0) + A * sc (m + 1)) := by
    intro t
    rw [abs_mul, abs_of_nonneg (hh0 t)]
    have h1 := Wt_nonneg hς hsep hA (K := K) (θs := 1 / 2) (mu := mu) t
    have h2 := Wt_le hς hsep hA (K := K) (θs := 1 / 2) (mu := mu) t
    have h3 := Wk_nonneg hς hA (K := K) (θs := 1 / 2) (m + 1) t
    have h4 := Wk_le hς hA (K := K) (θs := 1 / 2) (m + 1) t
    have : |Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t| ≤
        2 * (A * sc 0) + A * sc (m + 1) := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul (hHm t) this (abs_nonneg _) ((hh0 t).trans (hHm t))
  have iH := fq_int hqc hqi hσ hhc hHm' y
  have iG := fq_int (f := gk h A K (1 / 2) sc (m + 1)) hqc hqi hσ (gk_cont hς hhc) hgkb y
  have iR := fq_int (f := fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t))
    hqc hqi hσ (hhc.mul (hWtc.sub hWkc)) hrb y
  have hp : pr h A K (1 / 2) mu sc = fun t => (Zp h A K (1 / 2) mu sc)⁻¹ *
      (h t + (gk h A K (1 / 2) sc (m + 1) t +
        h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t))) := by
    funext t; unfold pr gk; field_simp; ring
  rw [hp, DD_const_mul, DD_add iH (by
      exact (iG.add iR).congr (Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)),
    DD_add iG iR]
  have hleft : DD (gk h A K (1 / 2) sc (m + 1)) (qtail a K) (sc (m + 1)) y θ =
      ∫ t, gk h A K (1 / 2) sc (m + 1) t * qtail a K ((y - t) / sc (m + 1)) := by
    apply DD_left iG
    intro t ht
    unfold gk
    by_contra hne
    have hW : Wk A K (1 / 2) sc (m + 1) t ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    have hu := Wk_ne_supp hW
    have hk : ((m + 1 + 1 : ℕ) : ℝ) = m + 2 := by push_cast; ring
    rw [hk] at hu
    have h1 : (1 / 2 - t) / sc (m + 1) > 1 / 4 + 2 * (m + 2) := by linarith [hu.1]
    rw [gt_iff_lt, lt_div_iff₀ hσ] at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := mul_nonneg this hσ.le
    nlinarith
  have hsplit := split (k := m + 1) (θs := 1 / 2) (K := K) hς hA ha hhc hh0 (hhi := Hm)
    (fun t _ => hHm t) y hy
  rw [hleft, hsplit]
  field_simp
  ring

include ha hA hς hsep hhc hh0 hHm in
/-- The remaining wiggles contribute little near `1/2`. -/
lemma rest_bound (m : ℕ) {R : ℝ} (hR : sc (m + 1) / 16 ≤ R) (hmu : 1 / 2 + 2 * R ≤ 2 * mu - 1 / 2)
    (y θ : ℝ) (hy : |y - 1 / 2| ≤ sc (m + 1) / 16) :
    |DD (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t))
        (qtail a K) (sc (m + 1)) y θ| ≤
      Hm * (A * sc (m + 2)) * sc (m + 1) +
        Hm * (A * sc 0) * (sc (m + 1) * ((1 + 2 * a) *
          exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))))) +
        Hm * (A * sc 0) * (sc (m + 1) * ((1 + 2 * a) * exp (-(R / sc (m + 1))))) := by
  have hσ := hς (m + 1)
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha
  have hq0 : ∀ e, 0 ≤ qtail a K e := fun e =>
    le_trans (by positivity) (qtail_lo ha e)
  have hq1 : ∫ e, qtail a K e = 1 := qtail_one ha
  have hqhi : ∀ e, qtail a K e ≤ (1 + 2 * a) * exp (-|e|) := qtail_hi ha
  have hHm' : ∀ t, |h t| ≤ Hm := fun t => by rw [abs_of_nonneg (hh0 t)]; exact hHm t
  have hHm0 : 0 ≤ Hm := (hh0 0).trans (hHm 0)
  have hWkc : Continuous (Wk A K (1 / 2) sc (m + 1)) := Wk_cont hς (m + 1)
  have hWtc : Continuous (Wt A K (1 / 2) mu sc) := Wt_cont hς hsep hA
  have hgc : Continuous (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t)) :=
    hhc.mul (hWtc.sub hWkc)
  have hrb : ∀ t, |h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t)| ≤
      Hm * (A * sc (m + 2)) + Hm * (A * sc 0) * (Iic (1 / 2 - sc m * (2 * m + 2))).indicator 1 t +
        Hm * (A * sc 0) * (Ioi (2 * mu - 1 / 2)).indicator 1 t := by
    intro t
    rw [abs_mul, abs_of_nonneg (hh0 t)]
    have := Wt_sub_le hς hsep hA (K := K) (θs := 1 / 2) (mu := mu) m t
    have h1 := mul_le_mul (hHm t) this (abs_nonneg _) hHm0
    linarith
  have hbd := le_trans (DD_abs_le (θ := θ) hq0 (fq_int hqc hqi hσ hgc (fun t => (hrb t).trans (by
      have h1 : (Iic (1 / 2 - sc m * (2 * m + 2))).indicator (1 : ℝ → ℝ) t ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) t |>.trans (le_refl _)
      have h2 : (Ioi (2 * mu - 1 / 2)).indicator (1 : ℝ → ℝ) t ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) t |>.trans (le_refl _)
      have h3 : 0 ≤ Hm * (A * sc 0) := mul_nonneg hHm0 (mul_nonneg hA (hς 0).le)
      calc _ ≤ Hm * (A * sc (m + 2)) + Hm * (A * sc 0) * 1 + Hm * (A * sc 0) * 1 := by gcongr
        _ = _ := rfl)) y))
    (int_pw_bound hqc hqi hq0 hq1 hσ hgc y _ _ _ _ (mul_nonneg hHm0 (mul_nonneg hA (hς 0).le)) hrb)
  refine hbd.trans ?_
  have hsm : sc (m + 1) * (2 * m + 5) ≤ sc m := hsep m
  have hE1 : 0 ≤ (sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1) := by
    apply div_nonneg _ hσ.le
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [hς m]
  have t1 : 1 - Qc (qtail a K) ((y - (1 / 2 - sc m * (2 * m + 2))) / sc (m + 1)) ≤
      (1 + 2 * a) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) := by
    have hmono := Qc_mono hqi hq0
    have hge : (sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1) ≤
        (y - (1 / 2 - sc m * (2 * m + 2))) / sc (m + 1) := by
      apply div_le_div_of_nonneg_right _ hσ.le
      linarith [(abs_le.1 hy).1]
    have := one_sub_Qc_le hqi hq1 hqhi hE1
    linarith [hmono hge]
  have t2 : Qc (qtail a K) ((y - (2 * mu - 1 / 2)) / sc (m + 1)) ≤
      (1 + 2 * a) * exp (-(R / sc (m + 1))) := by
    have hmono := Qc_mono hqi hq0
    have hle : (y - (2 * mu - 1 / 2)) / sc (m + 1) ≤ -(R / sc (m + 1)) := by
      rw [← neg_div]
      apply div_le_div_of_nonneg_right _ hσ.le
      linarith [(abs_le.1 hy).2]
    have hR0 : 0 ≤ R / sc (m + 1) := div_nonneg (by linarith [hσ.le]) hσ.le
    exact (hmono hle).trans (Qc_tail_neg hqi hqhi hR0)
  have h3 : 0 ≤ Hm * (A * sc 0) := mul_nonneg hHm0 (mul_nonneg hA (hς 0).le)
  gcongr

end setting

/-! ## The constants of the crossing-failure estimate -/

/-- Tail weight. -/
def cfT (a R σ : ℝ) : ℝ := (1 + 2 * a) * exp (-(R / (2 * σ)))

/-- Bound for the other wiggles. -/
def cfRB (a A Hm R : ℝ) (sc : ℕ → ℝ) (m : ℕ) : ℝ :=
  Hm * (A * sc (m + 2)) * sc (m + 1) +
    Hm * (A * sc 0) * (sc (m + 1) * ((1 + 2 * a) *
      exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))))) +
    Hm * (A * sc 0) * (sc (m + 1) * ((1 + 2 * a) * exp (-(R / sc (m + 1)))))

/-- Lattice step. -/
def cfΔ (K : ℝ) (sc : ℕ → ℝ) (m : ℕ) : ℝ := sc (m + 1) / (2 * Mf K (m + 2))

/-- Bound for the variation between neighbouring lattice points (times `Zp`). -/
def cfV (a K A Hm R η hhi : ℝ) (sc : ℕ → ℝ) (m : ℕ) : ℝ :=
  3 * (η * cfΔ K sc m * sc (m + 1) + 2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1))) +
      2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1)))) +
    2 * (hhi * (sc (m + 1) * cfΔ K sc m)) +
    hhi * (A * sc (m + 1)) * (2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) *
      (cfΔ K sc m / sc (m + 1)) / Zn (gt a K)) * sc (m + 1) +
    2 * cfRB a A Hm R sc m

/-- The resonance gap (times `Zp`). -/
def cfG (a K A hlo : ℝ) (sc : ℕ → ℝ) (m : ℕ) : ℝ :=
  a * A * hlo * sc (m + 1) ^ 2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) * (441 / 262144) / Zn (gt a K)

/-- Bound for the smooth resonance part. -/
def cfZ (a K A hhi : ℝ) (sc : ℕ → ℝ) (m : ℕ) : ℝ :=
  hhi * (A * sc (m + 1)) * (2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) / Zn (gt a K)) * sc (m + 1)

/-- Error in the value of the smooth part at the ends. -/
def cfE (a Hm R η σ d : ℝ) : ℝ :=
  η * (8 * ((1 + 2 * a) * exp d) * σ ^ 2) + 2 * Hm * (σ * cfT a R σ) + 2 * Hm * (σ * cfT a R σ)

/-- The slowly varying part of the signed mass (times `1/Zp`). -/
def cfS (h : ℝ → ℝ) (a K A mu : ℝ) (sc : ℕ → ℝ) (m : ℕ) (y θ : ℝ) : ℝ :=
  (DD h (qtail a K) (sc (m + 1)) y θ + Z0 h A K (1 / 2) a sc (m + 1) y +
    DD (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t))
      (qtail a K) (sc (m + 1)) y θ) / Zp h A K (1 / 2) mu sc

section main
variable {a K A mu : ℝ} {sc : ℕ → ℝ} {h : ℝ → ℝ} {Hm R η hlo hhi : ℝ}
  (ha : 0 < a) (hA : 0 ≤ A) (hς : ∀ k, 0 < sc k) (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
  (hhc : Continuous h) (hh0 : ∀ t, 0 ≤ h t) (hHm : ∀ t, h t ≤ Hm) (hη : 0 ≤ η)
  (hlip : ∀ t t', t ∈ Icc (1 / 2 - R) (1 / 2 + R) → t' ∈ Icc (1 / 2 - R) (1 / 2 + R) →
    |h t - h t'| ≤ η * |t - t'|)
  (hlo_le : ∀ t ∈ Icc (1 / 2 - R) (1 / 2 + R), hlo ≤ h t)
  (hhi_le : ∀ t ∈ Icc (1 / 2 - R) (1 / 2 + R), h t ≤ hhi)

omit hlo_le in
include ha hA hς hsep hhc hh0 hHm hη hlip hhi_le in
lemma act_loc (m : ℕ) (hwin : sc (m + 1) * (2 * m + 5) ≤ R / 2) (t : ℝ)
    (ht : Act (1 / 2) sc (m + 1) t) : t ∈ Icc (1 / 2 - R) (1 / 2 + R) := by
  unfold Act at ht
  have hk : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  rw [hk] at ht
  have hσ := hς (m + 1)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 0 < sc (m + 1) * (2 * (m + 1) + 2) := by positivity
  constructor <;> nlinarith [ht.1, ht.2]

set_option maxHeartbeats 1000000 in
omit hlo_le in
include ha hA hς hsep hhc hh0 hHm hη hlip hhi_le in
/-- Variation of the slowly varying part between neighbouring lattice points. -/
lemma cf_var (m : ℕ) (hZp : 0 < Zp h A K (1 / 2) mu sc)
    (hwin : sc (m + 1) * (2 * m + 5) ≤ R / 2) (hmu : 1 / 2 + 2 * R ≤ 2 * mu - 1 / 2)
    (hM8 : 8 ≤ Mf K (m + 2)) (e e' : ℝ) (hee : e ≤ e')
    (hyΔ : yy (qtail a K) (sc (m + 1)) e' = yy (qtail a K) (sc (m + 1)) e + cfΔ K sc m)
    (hn : |yy (qtail a K) (sc (m + 1)) e - 1 / 2| ≤ sc (m + 1) * (1 / 16))
    (hn' : |yy (qtail a K) (sc (m + 1)) e' - 1 / 2| ≤ sc (m + 1) * (1 / 16))
    (hc : |Qc (qtail a K) e - 1 / 2| ≤ sc (m + 1) * (1 / 16))
    (hc' : |Qc (qtail a K) e' - 1 / 2| ≤ sc (m + 1) * (1 / 16)) :
    |cfS h a K A mu sc m (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e') -
      cfS h a K A mu sc m (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e)| ≤
      cfV a K A Hm R η hhi sc m / Zp h A K (1 / 2) mu sc := by
  have hσ := hς (m + 1)
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha.le
  have hq0 : ∀ e, 0 ≤ qtail a K e := fun e => le_trans (by positivity) (qtail_lo ha.le e)
  have hq1 : ∫ e, qtail a K e = 1 := qtail_one ha.le
  have hqhi : ∀ e, qtail a K e ≤ (1 + 2 * a) * exp (-|e|) := qtail_hi ha.le
  have hHm' : ∀ t, |h t| ≤ Hm := fun t => by rw [abs_of_nonneg (hh0 t)]; exact hHm t
  have hHm0 : 0 ≤ Hm := (hh0 0).trans (hHm 0)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR : 0 < R := by nlinarith
  have hσ16 : sc (m + 1) * (1 / 16) ≤ R / 2 := by nlinarith
  have hM0 : 0 < Mf K (m + 2) := by linarith
  have hΔ0 : 0 ≤ cfΔ K sc m := by unfold cfΔ; positivity
  have hΔσ : cfΔ K sc m ≤ sc (m + 1) * (1 / 16) := by
    unfold cfΔ; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hθθ : Qc (qtail a K) e ≤ Qc (qtail a K) e' := Qc_mono hqi hq0 hee
  have hθ'Δ : Qc (qtail a K) e' ≤ Qc (qtail a K) e + cfΔ K sc m := by
    have h2 := hyΔ
    unfold yy at h2
    nlinarith
  have hc1' := abs_le.1 hc
  have hc2' := abs_le.1 hc'
  have hn1 := abs_le.1 hn
  have hn2 := abs_le.1 hn'
  have hFl : ∀ t ∈ Ioc (Qc (qtail a K) e') (Qc (qtail a K) e + cfΔ K sc m), |h t| ≤ hhi := by
    intro t ht
    rw [abs_of_nonneg (hh0 t)]
    exact hhi_le t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have bv := base_var hqc hqi hq0 hq1 hσ hhc hHm' hη hlip (yy (qtail a K) (sc (m + 1)) e)
    (cfΔ K sc m) (Qc (qtail a K) e) (Qc (qtail a K) e') hhi hΔ0 hθ'Δ hFl
  rw [← hyΔ, yy_sub hσ, yy_sub hσ] at bv
  have t1 : 1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1)) ≤
      cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := one_sub_Qc_le hqi hq1 hqhi hE0
    have h2 : R / (2 * sc (m + 1)) ≤ (yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1) := by
      rw [show R / (2 * sc (m + 1)) = (R / 2) / sc (m + 1) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have t2 : Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R - cfΔ K sc m)) /
      sc (m + 1)) ≤ cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := Qc_tail_neg hqi hqhi hE0
    have h2 : (yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R - cfΔ K sc m)) / sc (m + 1) ≤
        -(R / (2 * sc (m + 1))) := by
      rw [show -(R / (2 * sc (m + 1))) = (-(R / 2)) / sc (m + 1) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have hhi0 : 0 ≤ hhi := (hh0 (1 / 2)).trans (hhi_le _ ⟨by linarith, by linarith⟩)
  have bv' : |DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e') -
      DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e)| ≤
      3 * (η * cfΔ K sc m * sc (m + 1) + 2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1))) +
        2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1)))) + 2 * (hhi * (sc (m + 1) * cfΔ K sc m)) := by
    refine bv.trans ?_
    have h4 : hhi * (sc (m + 1) * (Qc (qtail a K) e' - Qc (qtail a K) e)) ≤
        hhi * (sc (m + 1) * cfΔ K sc m) := by
      apply mul_le_mul_of_nonneg_left _ hhi0
      apply mul_le_mul_of_nonneg_left _ hσ.le
      linarith
    have h5 : 2 * Hm * (sc (m + 1) * (1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e -
        (1 / 2 - R)) / sc (m + 1)))) ≤ 2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1))) := by
      gcongr
    have h6 : 2 * Hm * (sc (m + 1) * Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e -
        (1 / 2 + R - cfΔ K sc m)) / sc (m + 1))) ≤ 2 * Hm * (sc (m + 1) * cfT a R (sc (m + 1))) := by
      gcongr
    linarith
  have hhiA : ∀ t, Act (1 / 2) sc (m + 1) t → h t ≤ hhi := fun t ht =>
    hhi_le t (act_loc ha hA hς hsep hhc hh0 hHm hη hlip hhi_le m hwin t ht)
  have zv := Z0_var hς hA ha.le hhc hh0 hhiA (K := K) (yy (qtail a K) (sc (m + 1)) e)
    (yy (qtail a K) (sc (m + 1)) e')
    (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    (by linarith)
  rw [hyΔ, show yy (qtail a K) (sc (m + 1)) e + cfΔ K sc m - yy (qtail a K) (sc (m + 1)) e =
    cfΔ K sc m by ring, ← hyΔ] at zv
  have r1 := rest_bound (K := K) ha.le hA hς hsep hhc hh0 hHm m (by linarith) hmu
    (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) (by linarith [abs_le.2 ⟨hn1.1, hn1.2⟩])
  have r2 := rest_bound (K := K) ha.le hA hς hsep hhc hh0 hHm m (by linarith) hmu
    (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e') (by linarith [abs_le.2 ⟨hn2.1, hn2.2⟩])
  unfold cfS
  rw [← sub_div, abs_div, abs_of_pos hZp]
  apply div_le_div_of_nonneg_right _ hZp.le
  unfold cfV cfRB
  unfold cfRB at r1 r2
  set X1 := DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e') -
    DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e)
  set X2 := Z0 h A K (1 / 2) a sc (m + 1) (yy (qtail a K) (sc (m + 1)) e') -
    Z0 h A K (1 / 2) a sc (m + 1) (yy (qtail a K) (sc (m + 1)) e)
  set X3 := DD (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t)) (qtail a K)
    (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e')
  set X4 := DD (fun t => h t * (Wt A K (1 / 2) mu sc t - Wk A K (1 / 2) sc (m + 1) t)) (qtail a K)
    (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e)
  have : (DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e') (Qc (qtail a K) e') +
      Z0 h A K (1 / 2) a sc (m + 1) (yy (qtail a K) (sc (m + 1)) e') + X3 -
      (DD h (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) +
      Z0 h A K (1 / 2) a sc (m + 1) (yy (qtail a K) (sc (m + 1)) e) + X4)) = X1 + X2 + (X3 - X4) := by
    simp only [X1, X2]; ring
  rw [this]
  have habs := abs_add_three X1 X2 (X3 - X4)
  have hsub := abs_sub X3 X4
  linarith

omit hhi_le in
include ha hA hς hsep hhc hh0 hHm hη hlip hlo_le in
/-- The slowly varying part is nonnegative at the left end of the lattice. -/
lemma cf_left (m : ℕ) (hZp : 0 < Zp h A K (1 / 2) mu sc) (hhlo : 0 < hlo)
    (hwin : sc (m + 1) * (2 * m + 5) ≤ R / 2) (hmu : 1 / 2 + 2 * R ≤ 2 * mu - 1 / 2)
    (hσc : sc (m + 1) ≤ 1 / (4 * (1 + 2 * a)) * exp (-1)) {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16)
    (he : yy (qtail a K) (sc (m + 1)) e = 1 / 2 - sc (m + 1) * d)
    (hleft : cfE a Hm R η (sc (m + 1)) d + cfRB a A Hm R sc m ≤
      hlo * (sc (m + 1) * (sc (m + 1) * d))) :
    0 ≤ cfS h a K A mu sc m (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) := by
  have hσ := hς (m + 1)
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha.le
  have hqlo : ∀ e, 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qtail a K e := qtail_lo ha.le
  have hq0 : ∀ e, 0 ≤ qtail a K e := fun e => le_trans (by positivity) (hqlo e)
  have hq1 : ∫ e, qtail a K e = 1 := qtail_one ha.le
  have hqhi : ∀ e, qtail a K e ≤ (1 + 2 * a) * exp (-|e|) := qtail_hi ha.le
  have hsym : ∀ e, qtail a K (-e) = qtail a K e := qtail_symm
  have hc1 : (0 : ℝ) ≤ 1 / (4 * (1 + 2 * a)) := by positivity
  have hHm' : ∀ t, |h t| ≤ Hm := fun t => by rw [abs_of_nonneg (hh0 t)]; exact hHm t
  have hHm0 : 0 ≤ Hm := (hh0 0).trans (hHm 0)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hwp : 0 < sc (m + 1) * (2 * m + 5) := by positivity
  have hR : 0 < R := by linarith
  have hσR : sc (m + 1) ≤ R / 2 :=
    le_trans (le_mul_of_one_le_right hσ.le (by linarith)) hwin
  have hσd : sc (m + 1) * d ≤ sc (m + 1) * (1 / 16) := mul_le_mul_of_nonneg_left hd1 hσ.le
  have hσd0 : 0 ≤ sc (m + 1) * d := mul_nonneg hσ.le hd0
  obtain ⟨he0, hed, hθd⟩ := cutoff_below hqi hq0 hq1 hqlo hsym hc1 hσ hσc hd0 (by linarith) he
  have hy := he
  unfold yy at hy
  have hσe : sc (m + 1) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ.le he0
  have hθ : Qc (qtail a K) e ∈ Icc (1 / 2 - R) (1 / 2 + R) := by
    constructor <;> linarith
  have bvl := base_value hqc hqi hq0 hq1 hσ hqhi hhc hHm' hη hlip
    (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) hθ
  rw [yy_sub hσ] at bvl
  have hyabs : |yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| / sc (m + 1) ≤ d := by
    rw [← abs_of_pos hσ, ← abs_div, abs_of_pos hσ, yy_sub hσ, abs_of_nonpos he0]; linarith
  have t1 : 1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1)) ≤
      cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := one_sub_Qc_le hqi hq1 hqhi hE0
    have h2 : R / (2 * sc (m + 1)) ≤ (yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1) := by
      rw [show R / (2 * sc (m + 1)) = (R / 2) / sc (m + 1) by field_simp]
      apply div_le_div_of_nonneg_right _ hσ.le
      rw [he]; linarith
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have t2 : Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) / sc (m + 1)) ≤
      cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := Qc_tail_neg hqi hqhi hE0
    have h2 : (yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) / sc (m + 1) ≤
        -(R / (2 * sc (m + 1))) := by
      rw [show -(R / (2 * sc (m + 1))) = (-(R / 2)) / sc (m + 1) by field_simp]
      apply div_le_div_of_nonneg_right _ hσ.le
      rw [he]; linarith
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have hexp : exp (|yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| / sc (m + 1)) ≤ exp d :=
    exp_le_exp.2 hyabs
  have hc2 : 0 ≤ 1 + 2 * a := by linarith
  have herr : η * (8 * ((1 + 2 * a) * exp (|yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| /
      sc (m + 1))) * sc (m + 1) ^ 2) +
      2 * Hm * (sc (m + 1) * (1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) /
        sc (m + 1)))) +
      2 * Hm * (sc (m + 1) * Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) /
        sc (m + 1))) ≤ cfE a Hm R η (sc (m + 1)) d := by
    unfold cfE
    gcongr
  have hmain : hlo * (sc (m + 1) * (sc (m + 1) * d)) ≤
      h (Qc (qtail a K) e) * (sc (m + 1) * (1 - 2 * Qc (qtail a K) e)) := by
    have h1 := hlo_le _ hθ
    have h2 : sc (m + 1) * d ≤ 1 - 2 * Qc (qtail a K) e := by linarith
    have h3 : sc (m + 1) * (sc (m + 1) * d) ≤ sc (m + 1) * (1 - 2 * Qc (qtail a K) e) :=
      mul_le_mul_of_nonneg_left h2 hσ.le
    have h4 : 0 ≤ sc (m + 1) * (sc (m + 1) * d) := by positivity
    exact mul_le_mul h1 h3 h4 (le_trans hhlo.le h1)
  have hz := Z0_nonneg hς hA ha.le hh0 (K := K) (θs := 1 / 2) (k := m + 1)
    (yy (qtail a K) (sc (m + 1)) e)
  have hr := rest_bound (K := K) ha.le hA hς hsep hhc hh0 hHm m (by linarith) hmu
    (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) (by rw [he]; rw [abs_le]; constructor <;> linarith)
  unfold cfRB at hleft
  unfold cfS
  apply div_nonneg _ hZp.le
  have := (abs_le.1 bvl).1
  have := (abs_le.1 hr).1
  linarith

omit hhi_le in
include ha hA hς hsep hhc hh0 hHm hη hlip hlo_le hhi_le in
/-- The slowly varying part is negative at the right end of the lattice. -/
lemma cf_right (m : ℕ) (hZp : 0 < Zp h A K (1 / 2) mu sc) (hhlo : 0 < hlo)
    (hwin : sc (m + 1) * (2 * m + 5) ≤ R / 2) (hmu : 1 / 2 + 2 * R ≤ 2 * mu - 1 / 2)
    (hσc : sc (m + 1) ≤ 1 / (4 * (1 + 2 * a)) * exp (-1)) {d e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 16)
    (he : yy (qtail a K) (sc (m + 1)) e = 1 / 2 + sc (m + 1) * d)
    (hright : cfE a Hm R η (sc (m + 1)) d + cfRB a A Hm R sc m + cfZ a K A hhi sc m <
      hlo * (sc (m + 1) * (sc (m + 1) * d))) :
    cfS h a K A mu sc m (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) < 0 := by
  have hσ := hς (m + 1)
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha.le
  have hqlo : ∀ e, 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qtail a K e := qtail_lo ha.le
  have hq0 : ∀ e, 0 ≤ qtail a K e := fun e => le_trans (by positivity) (hqlo e)
  have hq1 : ∫ e, qtail a K e = 1 := qtail_one ha.le
  have hqhi : ∀ e, qtail a K e ≤ (1 + 2 * a) * exp (-|e|) := qtail_hi ha.le
  have hsym : ∀ e, qtail a K (-e) = qtail a K e := qtail_symm
  have hc1 : (0 : ℝ) ≤ 1 / (4 * (1 + 2 * a)) := by positivity
  have hHm' : ∀ t, |h t| ≤ Hm := fun t => by rw [abs_of_nonneg (hh0 t)]; exact hHm t
  have hHm0 : 0 ≤ Hm := (hh0 0).trans (hHm 0)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hwp : 0 < sc (m + 1) * (2 * m + 5) := by positivity
  have hR : 0 < R := by linarith
  have hσR : sc (m + 1) ≤ R / 2 :=
    le_trans (le_mul_of_one_le_right hσ.le (by linarith)) hwin
  have hσd : sc (m + 1) * d ≤ sc (m + 1) * (1 / 16) := mul_le_mul_of_nonneg_left hd1 hσ.le
  have hσd0 : 0 ≤ sc (m + 1) * d := mul_nonneg hσ.le hd0
  obtain ⟨he0, hed, hθd⟩ := cutoff_above hqi hq0 hq1 hqlo hsym hc1 hσ hσc hd0 (by linarith) he
  have hy := he
  unfold yy at hy
  have hσe : 0 ≤ sc (m + 1) * e := mul_nonneg hσ.le he0
  have hθ : Qc (qtail a K) e ∈ Icc (1 / 2 - R) (1 / 2 + R) := by
    constructor <;> linarith
  have bvl := base_value hqc hqi hq0 hq1 hσ hqhi hhc hHm' hη hlip
    (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) hθ
  rw [yy_sub hσ] at bvl
  have hyabs : |yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| / sc (m + 1) ≤ d := by
    rw [← abs_of_pos hσ, ← abs_div, abs_of_pos hσ, yy_sub hσ, abs_of_nonneg he0]; linarith
  have t1 : 1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1)) ≤
      cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := one_sub_Qc_le hqi hq1 hqhi hE0
    have h2 : R / (2 * sc (m + 1)) ≤ (yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) / sc (m + 1) := by
      rw [show R / (2 * sc (m + 1)) = (R / 2) / sc (m + 1) by field_simp]
      apply div_le_div_of_nonneg_right _ hσ.le
      rw [he]; linarith
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have t2 : Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) / sc (m + 1)) ≤
      cfT a R (sc (m + 1)) := by
    have hE0 : 0 ≤ R / (2 * sc (m + 1)) := by positivity
    have h1 := Qc_tail_neg hqi hqhi hE0
    have h2 : (yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) / sc (m + 1) ≤
        -(R / (2 * sc (m + 1))) := by
      rw [show -(R / (2 * sc (m + 1))) = (-(R / 2)) / sc (m + 1) by field_simp]
      apply div_le_div_of_nonneg_right _ hσ.le
      rw [he]; linarith
    have h3 := Qc_mono hqi hq0 h2
    unfold cfT; linarith
  have hexp : exp (|yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| / sc (m + 1)) ≤ exp d :=
    exp_le_exp.2 hyabs
  have hc2 : 0 ≤ 1 + 2 * a := by linarith
  have herr : η * (8 * ((1 + 2 * a) * exp (|yy (qtail a K) (sc (m + 1)) e - Qc (qtail a K) e| /
      sc (m + 1))) * sc (m + 1) ^ 2) +
      2 * Hm * (sc (m + 1) * (1 - Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 - R)) /
        sc (m + 1)))) +
      2 * Hm * (sc (m + 1) * Qc (qtail a K) ((yy (qtail a K) (sc (m + 1)) e - (1 / 2 + R)) /
        sc (m + 1))) ≤ cfE a Hm R η (sc (m + 1)) d := by
    unfold cfE
    gcongr
  have hmain : h (Qc (qtail a K) e) * (sc (m + 1) * (1 - 2 * Qc (qtail a K) e)) ≤
      -(hlo * (sc (m + 1) * (sc (m + 1) * d))) := by
    have h1 := hlo_le _ hθ
    have h2 : 1 - 2 * Qc (qtail a K) e ≤ -(sc (m + 1) * d) := by linarith
    have h3 : sc (m + 1) * (1 - 2 * Qc (qtail a K) e) ≤ -(sc (m + 1) * (sc (m + 1) * d)) := by
      have := mul_le_mul_of_nonneg_left h2 hσ.le; linarith
    have h4 : 0 ≤ sc (m + 1) * (sc (m + 1) * d) := by positivity
    have h5 : sc (m + 1) * (1 - 2 * Qc (qtail a K) e) ≤ 0 := by linarith
    have h6 := mul_le_mul_of_nonpos_right h1 h5
    have h7 := mul_le_mul_of_nonneg_left h3 hhlo.le
    linarith
  have hhiA : ∀ t, Act (1 / 2) sc (m + 1) t → h t ≤ hhi := fun t ht =>
    hhi_le t (act_loc ha hA hς hsep hhc hh0 hHm hη hlip hhi_le m hwin t ht)
  have hz := Z0_le hς hA ha.le hhc hh0 hhiA (K := K) (yy (qtail a K) (sc (m + 1)) e)
    (by rw [he]; rw [abs_le]; constructor <;> linarith)
  have hr := rest_bound (K := K) ha.le hA hς hsep hhc hh0 hHm m (by linarith) hmu
    (yy (qtail a K) (sc (m + 1)) e) (Qc (qtail a K) e) (by rw [he]; rw [abs_le]; constructor <;> linarith)
  unfold cfRB at hright
  unfold cfZ at hright
  unfold cfS
  apply div_neg_of_neg_of_pos _ hZp
  have := (abs_le.1 bvl).2
  have := (abs_le.1 hr).2
  have hk : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℕ) := rfl
  linarith

include ha hA hς hsep hhc hh0 hHm hη hlip hlo_le hhi_le in
/-- **Crossing failure.**  At the resonant noise level `ς = sc (m+1)` the signed posterior mass at
the cutoff changes sign three times. -/
theorem crossing_failure (m N : ℕ) (hZp : 0 < Zp h A K (1 / 2) mu sc) (hhlo : 0 < hlo)
    (hwin : sc (m + 1) * (2 * m + 5) ≤ R / 2) (hmu : 1 / 2 + 2 * R ≤ 2 * mu - 1 / 2)
    (hσc : sc (m + 1) ≤ 1 / (4 * (1 + 2 * a)) * exp (-1))
    (hM8 : 8 ≤ Mf K (m + 2)) (hN : ((N : ℝ) + 1) / Mf K (m + 2) ≤ 1 / 16) (hN1 : 1 ≤ N)
    (hvar : 3 * cfV a K A Hm R η hhi sc m < cfG a K A hlo sc m)
    (hleft : cfE a Hm R η (sc (m + 1)) ((2 * N - 1) / (2 * Mf K (m + 2))) + cfRB a A Hm R sc m ≤
      hlo * (sc (m + 1) * (sc (m + 1) * ((2 * N - 1) / (2 * Mf K (m + 2))))))
    (hright : cfE a Hm R η (sc (m + 1)) ((2 * N + 1) / (2 * Mf K (m + 2))) + cfRB a A Hm R sc m +
      cfZ a K A hhi sc m < hlo * (sc (m + 1) * (sc (m + 1) * ((2 * N + 1) / (2 * Mf K (m + 2)))))) :
    ∃ e1 e2 e3 : ℝ, e1 < e2 ∧ e2 < e3 ∧
      0 < DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e1) (Qc (qtail a K) e1) ∧
      DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e2) (Qc (qtail a K) e2) < 0 ∧
      0 < DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e3) (Qc (qtail a K) e3) := by
  have hσ := hς (m + 1)
  have hM0 : 0 < Mf K (m + 2) := by linarith
  have hqc : Continuous (qtail a K) := qtail_cont
  have hqi : Integrable (qtail a K) := qtail_int ha.le
  have hqlo : ∀ e, 1 / (4 * (1 + 2 * a)) * exp (-|e|) ≤ qtail a K e := qtail_lo ha.le
  have hq0 : ∀ e, 0 ≤ qtail a K e := fun e => le_trans (by positivity) (hqlo e)
  have hq1 : ∫ e, qtail a K e = 1 := qtail_one ha.le
  have hsym : ∀ e, qtail a K (-e) = qtail a K e := qtail_symm
  have hc1 : (0 : ℝ) ≤ 1 / (4 * (1 + 2 * a)) := by positivity
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNM : ((N : ℝ) + 1) ≤ Mf K (m + 2) / 16 := by rw [div_le_iff₀ hM0] at hN; linarith
  obtain ⟨yL, hyL⟩ : ∃ yL : ℕ → ℝ, ∀ i, yL i = 1 / 2 + sc (m + 1) *
      (((i : ℝ) - 2 * N) / (2 * Mf K (m + 2))) := ⟨_, fun _ => rfl⟩
  choose eL heL using fun i => yy_surj hσ hqc hqi hq0 hq1 (yL i)
  have hyymono := yy_strictMono hσ hqi hq0 (q := qtail a K)
  have hymono : StrictMono yL := by
    intro i j hij
    rw [hyL, hyL]
    have : (i : ℝ) < j := by exact_mod_cast hij
    have : ((i : ℝ) - 2 * N) / (2 * Mf K (m + 2)) < ((j : ℝ) - 2 * N) / (2 * Mf K (m + 2)) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have := mul_lt_mul_of_pos_left this hσ
    linarith
  have hemono : StrictMono eL := by
    intro i j hij
    have := hymono hij
    rw [← heL i, ← heL j] at this
    exact hyymono.lt_iff_lt.1 this
  have hnear : ∀ i ≤ 4 * N + 2, |yL i - 1 / 2| ≤ sc (m + 1) * (1 / 16) := by
    intro i hi
    have hi' : (i : ℝ) ≤ 4 * N + 2 := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [hyL, add_sub_cancel_left, abs_mul, abs_of_pos hσ]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Mf K (m + 2)), div_le_iff₀ (by positivity)]
    have : |(i : ℝ) - 2 * N| ≤ 2 * N + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hcut : ∀ i ≤ 4 * N + 2, |eL i| ≤ 1 / 16 ∧
      |Qc (qtail a K) (eL i) - 1 / 2| ≤ sc (m + 1) * (1 / 16) := fun i hi =>
    cutoff_near hqi hq0 hq1 hqlo hsym hc1 hσ hσc (by norm_num) (by rw [heL]; exact hnear i hi)
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ i, S i = cfS h a K A mu sc m (yL i) (Qc (qtail a K) (eL i)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ i, P i = Pi h A K (1 / 2) a sc (m + 1) (yL i) /
      Zp h A K (1 / 2) mu sc := ⟨_, fun _ => rfl⟩
  have hD : ∀ i ≤ 4 * N + 2, DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1)) (yL i)
      (Qc (qtail a K) (eL i)) = S i + P i := by
    intro i hi
    have hy : |yL i - 1 / 2| ≤ sc (m + 1) / 8 := by have := hnear i hi; linarith
    have hθ : 1 / 2 - sc (m + 1) * 2 ≤ Qc (qtail a K) (eL i) := by
      have := (abs_le.1 (hcut i hi).2).1; linarith
    rw [decomp ha.le hA hς hsep hhc hh0 hHm m hZp (yL i) _ hy hθ, hS, hP]
    unfold cfS; ring
  have hMne : Mf K (m + 1 + 1) ≠ 0 := hM0.ne'
  have hPo : ∀ j ≤ 2 * N, P (2 * j + 1) = 0 := by
    intro j _
    have key : yL (2 * j + 1) = 1 / 2 + sc (m + 1) *
        ((2 * (((j : ℤ) - N : ℤ) : ℝ) + 1) / (2 * Mf K (m + 1 + 1))) := by
      rw [hyL]; push_cast; ring
    rw [hP, key, Pi_odd hς hMne, zero_div]
  have hhiA : ∀ t, Act (1 / 2) sc (m + 1) t → h t ≤ hhi := fun t ht =>
    hhi_le t (act_loc ha hA hς hsep hhc hh0 hHm hη hlip hhi_le m hwin t ht)
  have hloA : ∀ t, Act (1 / 2) sc (m + 1) t → hlo ≤ h t := fun t ht =>
    hlo_le t (act_loc ha hA hς hsep hhc hh0 hHm hη hlip hhi_le m hwin t ht)
  have hPe : ∀ j ≤ 2 * N + 1, cfG a K A hlo sc m / Zp h A K (1 / 2) mu sc ≤ P (2 * j) := by
    intro j hj
    have key : yL (2 * j) = 1 / 2 + sc (m + 1) * ((((j : ℤ) - N : ℤ) : ℝ) / Mf K (m + 1 + 1)) := by
      rw [hyL]; push_cast; field_simp
    have hj' : (j : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hi : |((((j : ℤ) - N : ℤ) : ℝ)) / Mf K (m + 1 + 1)| ≤ 1 / 16 := by
      push_cast
      rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
      have : |(j : ℝ) - N| ≤ N + 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    rw [hP, key]
    apply div_le_div_of_nonneg_right _ hZp.le
    exact Pi_even hς hA ha.le hhc hh0 hhiA hloA hhlo.le hM8 _ hi
  have hvar' : ∀ i < 2 * (2 * N) + 2, |S (i + 1) - S i| ≤
      cfV a K A Hm R η hhi sc m / Zp h A K (1 / 2) mu sc := by
    intro i hi
    have hi1 : i ≤ 4 * N + 2 := by omega
    have hi2 : i + 1 ≤ 4 * N + 2 := by omega
    have hyΔ : yy (qtail a K) (sc (m + 1)) (eL (i + 1)) =
        yy (qtail a K) (sc (m + 1)) (eL i) + cfΔ K sc m := by
      rw [heL, heL, hyL, hyL]; unfold cfΔ; push_cast; field_simp; ring
    rw [hS, hS, ← heL i, ← heL (i + 1)]
    exact cf_var ha hA hς hsep hhc hh0 hHm hη hlip hhi_le m hZp hwin hmu hM8 (eL i) (eL (i + 1))
      (hemono (Nat.lt_succ_self i)).le hyΔ (by rw [heL]; exact hnear i hi1)
      (by rw [heL]; exact hnear (i + 1) hi2) (hcut i hi1).2 (hcut (i + 1) hi2).2
  have hd0 : (0 : ℝ) ≤ (2 * N - 1) / (2 * Mf K (m + 2)) := div_nonneg (by linarith) (by positivity)
  have hd0' : (2 * (N : ℝ) - 1) / (2 * Mf K (m + 2)) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hd1 : (0 : ℝ) ≤ (2 * N + 1) / (2 * Mf K (m + 2)) := div_nonneg (by linarith) (by positivity)
  have hd1' : (2 * (N : ℝ) + 1) / (2 * Mf K (m + 2)) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : 0 ≤ S 1 := by
    rw [hS, ← heL 1]
    refine cf_left ha hA hς hsep hhc hh0 hHm hη hlip hlo_le m hZp hhlo hwin hmu hσc hd0 hd0' ?_ hleft
    rw [heL, hyL]; push_cast; field_simp; ring
  have h2 : S (2 * (2 * N) + 1) < 0 := by
    rw [hS, ← heL _]
    refine cf_right ha hA hς hsep hhc hh0 hHm hη hlip hlo_le hhi_le m hZp hhlo hwin hmu hσc hd1 hd1'
      ?_ hright
    rw [heL, hyL]; push_cast; field_simp; ring
  have hG : 3 * (cfV a K A Hm R η hhi sc m / Zp h A K (1 / 2) mu sc) <
      cfG a K A hlo sc m / Zp h A K (1 / 2) mu sc := by
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hvar hZp
  obtain ⟨i, hi1, hiL, s1, s2, s3⟩ := lattice_signs S P (2 * N) _ _ hPo hPe hvar' hG h1 h2
  refine ⟨eL (2 * i), eL (2 * i + 1), eL (2 * i + 2), hemono (by omega), hemono (by omega), ?_, ?_, ?_⟩
  · rw [heL, hD _ (by omega)]; exact s1
  · rw [heL, hD _ (by omega)]; exact s2
  · rw [heL, hD _ (by omega)]; exact s3

end main

end

end ReputationExit.CF


/-! # Crossing failure: explicit parameter conditions

The hypotheses `hvar`, `hleft`, `hright` of `crossing_failure` follow from simple explicit size
conditions on `K`, `η`, `m` and the scales `sc`. -/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS

noncomputable section

lemma exp_rel1 (m : ℕ) :
    exp (2 * ((m + 2 : ℕ) : ℝ)) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) = 1 := by
  rw [← exp_add]; push_cast; ring_nf; exact exp_zero

lemma exp_rel2 (m : ℕ) :
    exp (2 * ((m + 2 : ℕ) : ℝ)) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) = exp (-1) := by
  rw [← exp_add]; push_cast; ring_nf

/-- `1 / X ≤ 3 E` for `X = e^{2(m+2)}`, `E = e^{-(2(m+1)+3)}`. -/
lemma inv_X_le (m : ℕ) :
    1 / exp (2 * ((m + 2 : ℕ) : ℝ)) ≤ 3 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) := by
  have h := exp_rel2 m
  have hX := exp_pos (2 * ((m + 2 : ℕ) : ℝ))
  have h1 := exp_neg_one_gt_d9
  rw [div_le_iff₀ hX]
  nlinarith

lemma Y_le_one (m : ℕ) : exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ 1 := by
  rw [exp_le_one_iff]; have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith

lemma E_le_one (m : ℕ) : exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)) ≤ 1 := by
  rw [exp_le_one_iff]; have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith

section arith
variable {a K A Hm η hlo hhi δ : ℝ} {sc : ℕ → ℝ} (m : ℕ)

/-- The tail term of the smooth part. -/
lemma cfT_bound (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hσ : 0 < sc (m + 1)) (hHm : 0 ≤ Hm)
    (hT : Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    Hm * (sc (m + 1) * cfT a (1 / 8) (sc (m + 1))) ≤
      2 * (δ * (sc (m + 1) ^ 2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))) := by
  unfold cfT
  have h1 : 0 ≤ Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) := mul_nonneg hHm (exp_pos _).le
  calc Hm * (sc (m + 1) * ((1 + 2 * a) * exp (-(1 / 8 / (2 * sc (m + 1))))))
      = (sc (m + 1) * (1 + 2 * a)) * (Hm * exp (-(1 / 8 / (2 * sc (m + 1))))) := by ring
    _ ≤ (sc (m + 1) * 2) * (δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :=
        mul_le_mul (by nlinarith) hT h1 (by positivity)
    _ = _ := by ring

/-- The other wiggles. -/
lemma cfRB_bound (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hA : 0 ≤ A) (hσ : 0 < sc (m + 1))
    (hs0 : 0 ≤ sc 0) (hHm : 0 ≤ Hm) (hA0 : A * sc 0 ≤ 1)
    (hT : Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hm * A * sc (m + 2) ≤ δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    cfRB a A Hm (1 / 8) sc m ≤ 5 * (δ * (sc (m + 1) ^ 2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))) := by
  unfold cfRB
  set σ := sc (m + 1)
  set E := exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))
  set W := δ * σ * E
  have hW : 0 ≤ W := le_trans (mul_nonneg hHm (exp_pos _).le) hT
  have t1 : Hm * (A * sc (m + 2)) * σ ≤ W * σ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN2 hσ.le
  have hPn : 0 ≤ Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - σ / 16) / σ)) :=
    mul_nonneg (mul_nonneg hHm (mul_nonneg hA hs0)) (exp_pos _).le
  have t2 : Hm * (A * sc 0) * (σ * ((1 + 2 * a) * exp (-((sc m * (2 * m + 2) - σ / 16) / σ)))) ≤
      (σ * 2) * W := by
    calc _ = (σ * (1 + 2 * a)) * (Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - σ / 16) / σ))) := by
            ring
      _ ≤ (σ * 2) * W := mul_le_mul (by nlinarith) hP hPn (by positivity)
  have hexp : exp (-(1 / 8 / σ)) ≤ exp (-(1 / 8 / (2 * σ))) := by
    apply exp_le_exp.2
    have : 1 / 8 / (2 * σ) ≤ 1 / 8 / σ :=
      div_le_div_of_nonneg_left (by norm_num) hσ (by linarith)
    linarith
  have hHe : Hm * exp (-(1 / 8 / σ)) ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left hexp hHm) hT
  have t3 : Hm * (A * sc 0) * (σ * ((1 + 2 * a) * exp (-(1 / 8 / σ)))) ≤ (σ * 2) * W := by
    have hn : 0 ≤ Hm * exp (-(1 / 8 / σ)) := mul_nonneg hHm (exp_pos _).le
    calc _ = (σ * (1 + 2 * a) * (A * sc 0)) * (Hm * exp (-(1 / 8 / σ))) := by ring
      _ ≤ (σ * 2 * 1) * W := by
          apply mul_le_mul _ hHe hn (by positivity)
          apply mul_le_mul (by nlinarith) hA0 (mul_nonneg hA hs0) (by positivity)
      _ = (σ * 2) * W := by ring
  have : W * σ = δ * (σ ^ 2 * E) := by simp only [W]; ring
  nlinarith

variable {sc : ℕ → ℝ}

set_option maxHeartbeats 1000000 in
/-- The variation hypothesis of `crossing_failure`. -/
lemma cf_hvar_ok (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hσ : 0 < sc (m + 1))
    (hs0 : 0 ≤ sc 0) (hHm : 0 ≤ Hm) (hη : 0 ≤ η) (hhlo : 0 < hlo) (hhi0 : 0 ≤ hhi)
    (hA0 : A * sc 0 ≤ 1) (hK0 : 0 < K)
    (hK : 10 ^ 6 * (η + hhi) ≤ K * (a * A * hlo))
    (hδ : δ = a * A * hlo / 10 ^ 7)
    (hT : Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hm * A * sc (m + 2) ≤ δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    3 * cfV a K A Hm (1 / 8) η hhi sc m < cfG a K A hlo sc m := by
  have hRB := cfRB_bound m ha.le ha1 hA.le hσ hs0 hHm hA0 hT hN2 hP
  have hT' := cfT_bound m ha.le ha1 hσ hHm hT
  have hZ2 : 2 ≤ Zn (gt a K) := Zn_ge gt_cont (gt_nonneg ha.le) (gt_le ha.le)
  have hZ8 : Zn (gt a K) ≤ 4 * (1 + 2 * a) := Zn_le gt_cont (gt_nonneg ha.le) (gt_le ha.le)
  have hiX := inv_X_le m
  have hY := Y_le_one m
  have hY0 := exp_pos (-(2 * ((m + 1 : ℕ) : ℝ) + 2))
  unfold cfV cfG cfΔ Mf
  set σ := sc (m + 1)
  set E := exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))
  set X := exp (2 * ((m + 2 : ℕ) : ℝ))
  set Y := exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2))
  set Zq := Zn (gt a K)
  set u := σ ^ 2 * E
  have hE0 : 0 < E := exp_pos _
  have hX0 : 0 < X := exp_pos _
  have hu : 0 < u := by positivity
  -- the lattice step
  have hD : σ / (2 * (K * X)) * σ ≤ (3 / 2) * u / K := by
    have : σ / (2 * (K * X)) * σ = σ ^ 2 * (1 / X) / (2 * K) := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) hK0]
    have := mul_le_mul_of_nonneg_left hiX (sq_nonneg σ)
    nlinarith
  have hD' : σ * (σ / (2 * (K * X))) ≤ (3 / 2) * u / K := by linarith [mul_comm σ (σ / (2 * (K * X)))]
  have h4 : hhi * (A * σ) * (2 * Y * (σ / (2 * (K * X)) / σ) / Zq) * σ ≤ (3 / 2) * hhi * u / K := by
    have e1 : hhi * (A * σ) * (2 * Y * (σ / (2 * (K * X)) / σ) / Zq) * σ =
        (hhi * A * Y) * (σ ^ 2 * (1 / X)) / (K * Zq) := by field_simp
    rw [e1, div_le_div_iff₀ (by positivity) hK0]
    have hhAY : hhi * A * Y ≤ hhi := by
      calc hhi * A * Y ≤ hhi * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hA1 hhi0) hY hY0.le (by positivity)
        _ = hhi := by ring
    have hs : σ ^ 2 * (1 / X) ≤ 3 * u := by
      calc σ ^ 2 * (1 / X) ≤ σ ^ 2 * (3 * E) := mul_le_mul_of_nonneg_left hiX (sq_nonneg σ)
        _ = 3 * u := by simp only [u]; ring
    have h0 : 0 ≤ hhi * A * Y := by positivity
    have := mul_le_mul hhAY hs (by positivity) hhi0
    calc hhi * A * Y * (σ ^ 2 * (1 / X)) * K ≤ hhi * (3 * u) * K :=
          mul_le_mul_of_nonneg_right this hK0.le
      _ = (3 / 2) * hhi * u * (K * 2) := by ring
      _ ≤ (3 / 2) * hhi * u * (K * Zq) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ2 hK0.le) (by positivity)
  -- combine
  have hηu : η * u / K + hhi * u / K ≤ a * A * hlo * u / 10 ^ 6 := by
    rw [← add_div, div_le_div_iff₀ hK0 (by norm_num)]
    nlinarith
  have hηD : η * (σ / (2 * (K * X))) * σ ≤ η * ((3 / 2) * u / K) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD hη
  have hhD : hhi * (σ * (σ / (2 * (K * X)))) ≤ hhi * ((3 / 2) * u / K) :=
    mul_le_mul_of_nonneg_left hD' hhi0
  have hG : a * A * hlo * u * (441 / 262144) / 8 ≤ a * A * hlo * σ ^ 2 * E * (441 / 262144) / Zq := by
    have hP0 : 0 < a * A * hlo * u * (441 / 262144) := by positivity
    have : a * A * hlo * σ ^ 2 * E * (441 / 262144) = a * A * hlo * u * (441 / 262144) := by
      simp only [u]; ring
    rw [this]
    exact div_le_div_of_nonneg_left hP0.le (by linarith) (by linarith)
  have hδu : δ * u = a * A * hlo * u / 10 ^ 7 := by rw [hδ]; ring
  have e2 : η * ((3 / 2) * u / K) = (3 / 2) * (η * u / K) := by ring
  have e3 : hhi * ((3 / 2) * u / K) = (3 / 2) * (hhi * u / K) := by ring
  have e4 : (3 / 2) * hhi * u / K = (3 / 2) * (hhi * u / K) := by ring
  have hP0 : 0 < a * A * hlo * u := by positivity
  nlinarith

/-- The left end hypothesis of `crossing_failure`. -/
lemma cf_hleft_ok (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hσ : 0 < sc (m + 1))
    (hs0 : 0 ≤ sc 0) (hHm : 0 ≤ Hm) (hη : 0 ≤ η) (hhlo : 0 < hlo) (hA0 : A * sc 0 ≤ 1)
    (hηlo : η ≤ hlo / 2000) (hδ : δ = a * A * hlo / 10 ^ 7)
    (hT : Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hm * A * sc (m + 2) ≤ δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      δ * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (d : ℝ) (hd0 : 1 / 32 ≤ d) (hd1 : d ≤ 1 / 16) (extra : ℝ) (hextra : extra ≤ hlo * sc (m + 1) ^ 2 / 1000) :
    cfE a Hm (1 / 8) η (sc (m + 1)) d + cfRB a A Hm (1 / 8) sc m + extra <
      hlo * (sc (m + 1) * (sc (m + 1) * d)) := by
  have hRB := cfRB_bound m ha.le ha1 hA.le hσ hs0 hHm hA0 hT hN2 hP
  have hT' := cfT_bound m ha.le ha1 hσ hHm hT
  have hE1 := E_le_one m
  have hE0 := exp_pos (-(2 * ((m + 1 : ℕ) : ℝ) + 3))
  unfold cfE
  set σ := sc (m + 1)
  set E := exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))
  have hed : exp d ≤ 3 := by
    have := exp_one_lt_d9
    have : exp d ≤ exp 1 := exp_le_exp.2 (by linarith)
    linarith
  have h1 : η * (8 * ((1 + 2 * a) * exp d) * σ ^ 2) ≤ η * (48 * σ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hη
    have : (1 + 2 * a) * exp d ≤ 2 * 3 := mul_le_mul (by linarith) hed (exp_pos _).le (by norm_num)
    nlinarith [sq_nonneg σ]
  have hδu : δ * (σ ^ 2 * E) ≤ hlo * σ ^ 2 / 10 ^ 7 := by
    rw [hδ]
    have : a * A ≤ 1 := by nlinarith
    have h2 : a * A * hlo * (σ ^ 2 * E) ≤ 1 * hlo * (σ ^ 2 * 1) := by
      apply mul_le_mul (mul_le_mul this le_rfl hhlo.le (by norm_num)) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hE1 (sq_nonneg σ)
    have : a * A * hlo / 10 ^ 7 * (σ ^ 2 * E) = a * A * hlo * (σ ^ 2 * E) / 10 ^ 7 := by ring
    rw [this]; linarith
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hηs : η * (48 * σ ^ 2) ≤ hlo * σ ^ 2 * (48 / 2000) := by
    have := mul_le_mul_of_nonneg_right hηlo (by positivity : (0 : ℝ) ≤ 48 * σ ^ 2); linarith
  have hd : hlo * σ ^ 2 / 32 ≤ hlo * (σ * (σ * d)) := by
    have : hlo * (σ * (σ * d)) = hlo * σ ^ 2 * d := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hd0 (by positivity : (0 : ℝ) ≤ hlo * σ ^ 2); linarith
  have hpos : 0 < hlo * σ ^ 2 := by positivity
  linarith

end arith

set_option maxHeartbeats 1000000 in
/-- **Crossing failure with explicit conditions.** -/
theorem crossing_simple {a K A mu Hm η hlo hhi : ℝ} {sc : ℕ → ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hA : 0 < A) (hA1 : A ≤ 1) (hς : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
    (hhc : Continuous h) (hh0 : ∀ t, 0 ≤ h t) (hHm : ∀ t, h t ≤ Hm) (hη : 0 ≤ η)
    (hlip : ∀ t t', t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) → t' ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) →
      |h t - h t'| ≤ η * |t - t'|)
    (hlo_le : ∀ t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), hlo ≤ h t)
    (hhi_le : ∀ t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), h t ≤ hhi) (hhlo : 0 < hlo)
    (hZp : 0 < Zp h A K (1 / 2) mu sc) (hmu : 5 / 8 ≤ mu) (hs0 : sc 0 ≤ 1 / 16) (hA0 : A * sc 0 ≤ 1)
    (hK : 10 ^ 6 * (η + hhi) ≤ K * (a * A * hlo)) (hηlo : η ≤ hlo / 2000) (m : ℕ)
    (hm : hhi * A * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ hlo / 1000)
    (hT : Hm * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hm * A * sc (m + 2) ≤ a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hm * (A * sc 0) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    ∃ e1 e2 e3 : ℝ, e1 < e2 ∧ e2 < e3 ∧
      0 < DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e1) (Qc (qtail a K) e1) ∧
      DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e2) (Qc (qtail a K) e2) < 0 ∧
      0 < DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e3) (Qc (qtail a K) e3) := by
  have hmid : (1 / 2 : ℝ) ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) := ⟨by norm_num, by norm_num⟩
  have hlh : hlo ≤ hhi := le_trans (hlo_le _ hmid) (hhi_le _ hmid)
  have hhi0 : 0 ≤ hhi := by linarith
  have hHm0 : 0 ≤ Hm := le_trans (hh0 0) (hHm 0)
  have hs00 : 0 ≤ sc 0 := (hς 0).le
  have hσ := hς (m + 1)
  have haA : a * A ≤ 1 / 2 := by nlinarith
  have hK2 : 2 * 10 ^ 6 ≤ K := by
    have h1 : 10 ^ 6 * hlo ≤ K * (a * A * hlo) := by nlinarith
    by_contra hc; push_neg at hc
    have hK0 : K ≤ 0 ∨ 0 < K := le_or_gt K 0
    rcases hK0 with hK0 | hK0
    · have : K * (a * A * hlo) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0 (by positivity)
      nlinarith
    · have : K * (a * A * hlo) ≤ K * (1 / 2 * hlo) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right haA hhlo.le) hK0.le
      nlinarith
  have hK0 : 0 < K := by linarith
  -- window conditions
  have hwin : sc (m + 1) * (2 * m + 5) ≤ 1 / 8 / 2 := by
    have := hsep m
    have := sc_anti hς hsep (Nat.zero_le m)
    linarith
  have hmu' : 1 / 2 + 2 * (1 / 8 : ℝ) ≤ 2 * mu - 1 / 2 := by linarith
  have hσc : sc (m + 1) ≤ 1 / (4 * (1 + 2 * a)) * exp (-1) := by
    have h1 := sc_anti hς hsep (Nat.le_add_left 1 m)
    have h2 := hsep 0
    have h3 := exp_neg_one_gt_d9
    have h4 : 1 / 8 ≤ 1 / (4 * (1 + 2 * a)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    push_cast at h2
    nlinarith
  -- the lattice size
  have hX1 : 1 ≤ exp (2 * ((m + 2 : ℕ) : ℝ)) := one_le_exp (by positivity)
  have hM : 2 * 10 ^ 6 ≤ Mf K (m + 2) := by
    unfold Mf; nlinarith
  have hM8 : 8 ≤ Mf K (m + 2) := by linarith
  set M := Mf K (m + 2) with hMdef
  set F := ⌊M / 16⌋₊ with hF
  have hF1 : (F : ℝ) ≤ M / 16 := Nat.floor_le (by linarith)
  have hF2 : M / 16 < (F : ℝ) + 1 := Nat.lt_floor_add_one _
  have hF3 : 3 ≤ F := by
    have : ((3 : ℕ) : ℝ) ≤ M / 16 := by push_cast; linarith
    exact Nat.le_floor this
  set N := F - 1 with hN
  have hNc : (N : ℝ) = F - 1 := by rw [hN, Nat.cast_sub (by omega)]; simp
  have hN1 : 1 ≤ N := by omega
  have hNM : ((N : ℝ) + 1) / M ≤ 1 / 16 := by
    rw [div_le_iff₀ (by linarith)]; rw [hNc]; linarith
  have hM0 : 0 < M := by linarith
  have hd0 : 1 / 32 ≤ (2 * (N : ℝ) - 1) / (2 * M) := by
    rw [le_div_iff₀ (by linarith), hNc]; linarith
  have hd1 : (2 * (N : ℝ) - 1) / (2 * M) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by linarith), hNc]; linarith
  have hd0' : 1 / 32 ≤ (2 * (N : ℝ) + 1) / (2 * M) := by
    rw [le_div_iff₀ (by linarith), hNc]; linarith
  have hd1' : (2 * (N : ℝ) + 1) / (2 * M) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by linarith), hNc]; linarith
  have hvar := cf_hvar_ok m ha ha1 hA hA1 hσ hs00 hHm0 hη hhlo hhi0 hA0 hK0 hK rfl hT hN2 hP
  have hleft := cf_hleft_ok m ha ha1 hA hA1 hσ hs00 hHm0 hη hhlo hA0 hηlo rfl hT hN2 hP _ hd0 hd1 0
    (by positivity)
  have hcfZ : cfZ a K A hhi sc m ≤ hlo * sc (m + 1) ^ 2 / 1000 := by
    unfold cfZ
    have hZ2 : 2 ≤ Zn (gt a K) := Zn_ge gt_cont (gt_nonneg ha.le) (gt_le ha.le)
    have hY0 := exp_pos (-(2 * ((m + 1 : ℕ) : ℝ) + 2))
    have e1 : hhi * (A * sc (m + 1)) * (2 * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) / Zn (gt a K)) *
        sc (m + 1) = (hhi * A * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2))) * sc (m + 1) ^ 2 *
          (2 / Zn (gt a K)) := by ring
    rw [e1]
    have h2 : 2 / Zn (gt a K) ≤ 1 := by rw [div_le_one (by linarith)]; exact hZ2
    have h3 : 0 ≤ hhi * A * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) := by positivity
    calc _ ≤ (hhi * A * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2))) * sc (m + 1) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ hlo / 1000 * sc (m + 1) ^ 2 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  have hright := cf_hleft_ok m ha ha1 hA hA1 hσ hs00 hHm0 hη hhlo hA0 hηlo rfl hT hN2 hP _ hd0' hd1' _
    hcfZ
  exact crossing_failure ha hA.le hς hsep hhc hh0 hHm hη hlip hlo_le hhi_le m N hZp hhlo hwin hmu' hσc
    hM8 hNM hN1 hvar (by linarith) hright

end

end ReputationExit.CF


/-! # Crossing failure for the gain function of the comb game -/

namespace ReputationExit.CF

open MeasureTheory Set Filter Topology Real
open ReputationExit.CN ReputationExit.PB ReputationExit.CW ReputationExit.QS ReputationExit.FX

noncomputable section

lemma ZZ_pos_A3_aux (G : RegimeGame) {ς : ℝ} (hA3 : G.Assumption3 ς) (y : ℝ) :
    0 < ZZ G.p G.q ς y := by
    obtain ⟨-, -, hqpos, hppos, -, -, -, -, -, -, -, -, -, hpd, -⟩ := hA3
    have h1 := hpd y 0
    unfold RegimeGame.postDensity RegimeGame.postWeight at h1
    have h2 : 0 < G.p 0 * G.q ((y - 0) / ς) := mul_pos (hppos 0) (hqpos _)
    by_contra hc; push_neg at hc
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonneg_of_nonpos h2.le hc))

/-- At cost `c = 1` the gain at the cutoff signal `yy e` is the signed posterior mass. -/
lemma gain_one_eq (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς) (e : ℝ) :
    G.gain ς 1 (RegimeGame.cutoff (yy G.q ς e)).1 (yy G.q ς e) =
      DD G.p G.q ς (yy G.q ς e) (Qc G.q e) / ZZ G.p G.q ς (yy G.q ς e) := by
  have hA3' := hA3
  obtain ⟨-, -, hqpos, hppos, -, -, hqi, hq1, -, -, -, -, -, hpd, -⟩ := hA3'
  obtain ⟨θh, -, hθh⟩ := ReputationExit.cutoff_threshold G hς hqpos hqi hq1
  rw [(ReputationExit.gain_cost_difference G hς hA3 _ _ θh hθh).1 1,
    theta_yy G hς hqi (fun x => (hqpos x).le) θh hθh e, cdf_eq']
  have hZ : 0 < ZZ G.p G.q ς (yy G.q ς e) := ZZ_pos_A3_aux G hA3 _
  have hDD : DD G.p G.q ς (yy G.q ς e) (Qc G.q e) =
      2 * NN G.p G.q ς (yy G.q ς e) (Qc G.q e) - ZZ G.p G.q ς (yy G.q ς e) := rfl
  rw [hDD]
  field_simp
  ring

/-- **Crossing failure for the comb game.** -/
theorem gain_crossing (a K : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 2) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu8 : 5 / 8 ≤ mu)
    (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhint : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A : ℝ) (hA : 0 < A) (hA1 : A ≤ 1) (sc : ℕ → ℝ) (hς : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hs0 : sc 0 ≤ 1 / 16) (hA0 : A * sc 0 ≤ 1)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * π * (K * exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (η hlo hhi : ℝ) (hη : 0 ≤ η) (hhlo : 0 < hlo)
    (hlip : ∀ t t', t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) → t' ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) →
      |h t - h t'| ≤ η * |t - t'|)
    (hlo_le : ∀ t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), hlo ≤ h t)
    (hhi_le : ∀ t ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), h t ≤ hhi)
    (hK : 10 ^ 6 * (η + hhi) ≤ K * (a * A * hlo)) (hηlo : η ≤ hlo / 2000) (m : ℕ)
    (hSς : S * sc (m + 1) ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hm : hhi * A * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ hlo / 1000)
    (hT : Hb * exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hb * A * sc (m + 2) ≤ a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hb * (A * sc 0) * exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, pr h A K (1 / 2) mu sc, qtail a K⟩
    G.Assumption3 (sc (m + 1)) ∧
    ∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y1).1 y1 ∧
      G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y2).1 y2 < 0 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y3).1 y3 := by
  intro G
  have hK0 : 0 ≤ K := by
    have hmid : (1 / 2 : ℝ) ∈ Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) := ⟨by norm_num, by norm_num⟩
    have : 0 ≤ hhi := le_trans (hhpos _).le (hhi_le _ hmid)
    by_contra hc; push_neg at hc
    have : K * (a * A * hlo) < 0 := mul_neg_of_neg_of_pos hc (by positivity)
    nlinarith
  have hA3 : G.Assumption3 (sc (m + 1)) :=
    a3_wiggle a K ha.le hK0 cmax hcmax kappa mu hmu h h' S Hb hhd hhpos hhb hhint hhs hS hS0 A (1 / 2)
      hA.le sc hς hsep hsum hG _ (hς _) hSς
  refine ⟨hA3, ?_⟩
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  have hZp : 0 < Zp h A K (1 / 2) mu sc := Zp_pos hς hsep hA.le hhd hhpos hhb hhint
  obtain ⟨e1, e2, e3, h12, h23, s1, s2, s3⟩ := crossing_simple ha ha1 hA hA1 hς hsep hhc
    (fun t => (hhpos t).le) hhb hη hlip hlo_le hhi_le hhlo hZp hmu8 hs0 hA0 hK hηlo m hm hT hN2 hP
  have hσ := hς (m + 1)
  have hmono := yy_strictMono hσ (qtail_int ha.le) (fun e => le_trans (by positivity) (qtail_lo (K := K) ha.le e)) (q := qtail a K)
  have g := fun e => gain_one_eq G hσ hA3 e
  refine ⟨yy (qtail a K) (sc (m + 1)) e1, yy (qtail a K) (sc (m + 1)) e2,
    yy (qtail a K) (sc (m + 1)) e3, hmono h12, hmono h23, ?_, ?_, ?_⟩
  · have h1 : G.gain (sc (m + 1)) 1 (RegimeGame.cutoff (yy (qtail a K) (sc (m + 1)) e1)).1
        (yy (qtail a K) (sc (m + 1)) e1) = DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e1) (Qc (qtail a K) e1) / ZZ (pr h A K (1 / 2) mu sc)
        (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e1) := g e1
    rw [h1]; exact div_pos s1 (ZZ_pos_A3_aux G hA3 _)
  · have h1 : G.gain (sc (m + 1)) 1 (RegimeGame.cutoff (yy (qtail a K) (sc (m + 1)) e2)).1
        (yy (qtail a K) (sc (m + 1)) e2) = DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e2) (Qc (qtail a K) e2) / ZZ (pr h A K (1 / 2) mu sc)
        (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e2) := g e2
    rw [h1]; exact div_neg_of_neg_of_pos s2 (ZZ_pos_A3_aux G hA3 _)
  · have h1 : G.gain (sc (m + 1)) 1 (RegimeGame.cutoff (yy (qtail a K) (sc (m + 1)) e3)).1
        (yy (qtail a K) (sc (m + 1)) e3) = DD (pr h A K (1 / 2) mu sc) (qtail a K) (sc (m + 1))
        (yy (qtail a K) (sc (m + 1)) e3) (Qc (qtail a K) e3) / ZZ (pr h A K (1 / 2) mu sc)
        (qtail a K) (sc (m + 1)) (yy (qtail a K) (sc (m + 1)) e3) := g e3
    rw [h1]; exact div_pos s3 (ZZ_pos_A3_aux G hA3 _)

end

end ReputationExit.CF


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (a K : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 2) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu8 : 5 / 8 ≤ mu)
    (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhint : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A : ℝ) (hA : 0 < A) (hA1 : A ≤ 1) (sc : ℕ → ℝ) (hsc : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hs0 : sc 0 ≤ 1 / 16) (hA0 : A * sc 0 ≤ 1)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (η hlo hhi : ℝ) (hη : 0 ≤ η) (hhlo : 0 < hlo)
    (hlip : ∀ t t', t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) →
      t' ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) → |h t - h t'| ≤ η * |t - t'|)
    (hlo_le : ∀ t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), hlo ≤ h t)
    (hhi_le : ∀ t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), h t ≤ hhi)
    (hK : 10 ^ 6 * (η + hhi) ≤ K * (a * A * hlo)) (hηlo : η ≤ hlo / 2000) (m : ℕ)
    (hSς : S * sc (m + 1) ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hm : hhi * A * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ hlo / 1000)
    (hT : Hb * Real.exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hb * A * sc (m + 2) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hb * (A * sc 0) * Real.exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    let P : ℝ → ℝ → ℝ := fun M x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let F : ℝ → ℝ := fun x => ∑' n : ℕ, P (K * Real.exp (2 * n)) (x - 2 * n)
    let Zq : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (F e + F (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (F e + F (-e))) / Zq
    let W : ℝ → ℝ := fun θ => ∑' k : ℕ, A * sc k *
      P (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ))) ((1 / 2 - θ) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    let Wt : ℝ → ℝ := fun θ => W θ + W (2 * mu - θ)
    let Z : ℝ := ∫ t, h t * (1 + Wt t)
    let p : ℝ → ℝ := fun θ => h θ * (1 + Wt θ) / Z
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩
    G.Assumption3 (sc (m + 1)) ∧
    ∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y1).1 y1 ∧
      G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y2).1 y2 < 0 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y3).1 y3 := by
  intro P F Zq q W Wt Z p G
  exact ReputationExit.CF.gain_crossing a K ha ha1 cmax hcmax kappa mu hmu hmu8 h h' S Hb hhd hhpos hhb hhint hhs hS hS0 A hA hA1 sc hsc hsep hs0 hA0 hsum hG η hlo hhi hη hhlo hlip hlo_le hhi_le hK hηlo m hSς hm hT hN2 hP
