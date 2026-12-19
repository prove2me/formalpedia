-- Prove2me | solution 1 for ReputationExit.assumption_3_comb_wiggle_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:52:46.078922+00:00
-- url     : https://prove2.me/submissions/4f3b5c17-511b-417f-9a78-759aeabc61ac

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Theorems.hex_79.hex_77.Thm_ReputationExit_assumption_3_comparable_noise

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


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhi : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A θs : ℝ) (hA : 0 ≤ A) (sc : ℕ → ℝ) (hsc : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (ς : ℝ) (hς : 0 < ς) (hSς : S * ς ≤ 1 / (64 * (1 + 2 * a) ^ 2)) :
    let P : ℝ → ℝ → ℝ := fun M x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let F : ℝ → ℝ := fun x => ∑' n : ℕ, P (K * Real.exp (2 * n)) (x - 2 * n)
    let Zq : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (F e + F (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (F e + F (-e))) / Zq
    let W : ℝ → ℝ := fun θ => ∑' k : ℕ, A * sc k *
      P (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ))) ((θs - θ) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    let Wt : ℝ → ℝ := fun θ => W θ + W (2 * mu - θ)
    let Z : ℝ := ∫ t, h t * (1 + Wt t)
    let p : ℝ → ℝ := fun θ => h θ * (1 + Wt θ) / Z
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by
  intro P F Zq q W Wt Z p
  exact ReputationExit.CW.a3_wiggle a K ha hK cmax hcmax kappa mu hmu h h' S Hb hhd hhpos hhb hhi hhs hS hS0 A θs hA sc hsc hsep hsum hG ς hς hSς
