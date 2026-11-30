-- Prove2me | solution 1 for OpRiskInspection.RandomVsPeriodic.random_value_char
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:38.76913+00:00
-- url     : https://prove2.me/submissions/b0472dc7-6b64-4fa4-af2e-a6318210fc8d

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized
import Theorems.hex_e4.hex_70.Thm_OpRiskInspection_RandomVsPeriodic_lemma_3
import Theorems.hex_af.hex_9a.Thm_OpRiskInspection_RandomVsPeriodic_random_regimes

open MeasureTheory Set Real

namespace RVCore

lemma int_expMeasure (v : ℝ) (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ τ, f τ ∂(ProbabilityTheory.expMeasure v) = ∫ τ in Ioi 0, v * exp (-(v*τ)) * f τ := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (ProbabilityTheory.gammaPDF 1 v) from
      (ProbabilityTheory.measurable_gammaPDFReal 1 v).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1
  funext x
  simp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, smul_eq_mul,
    Set.indicator, mem_Ici]
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (by positivity)]
    simp [Real.Gamma_one]
  · simp

lemma tail_exp (k t : ℝ) (hk : 0 < k) : ∫ τ in Ioi t, k * exp (-(k*τ)) = exp (-(k*t)) := by
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -k) (by linarith) t
  simp only [neg_mul] at this
  rw [this]; field_simp

lemma lemA_bdd (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ t, |g t| ≤ B) (k : ℝ)
    (hk : 0 < k) :
    ∫ τ in Ioi 0, k * exp (-(k*τ)) * (∫ t in (0)..τ, g t) =
      ∫ t in Ioi 0, g t * exp (-(k*t)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  set F : ℝ → ℝ → ℝ := fun τ t => k * exp (-(k*τ)) * (if t ≤ τ then g t else 0) with hF
  have h1 : ∀ τ ∈ Ioi (0:ℝ), k * exp (-(k*τ)) * (∫ t in (0)..τ, g t) =
      ∫ t in Ioi 0, F τ t := by
    intro τ hτ
    simp only [hF]
    rw [integral_const_mul, intervalIntegral.integral_of_le (le_of_lt hτ)]
    congr 1
    have : (fun t => if t ≤ τ then g t else 0) = (Iic τ).indicator g := by
      funext t; simp [Set.indicator, mem_Iic]
    rw [this, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]
  rw [setIntegral_congr_fun measurableSet_Ioi h1]
  have hmeas : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    refine Measurable.mul (Measurable.mul measurable_const ?_) ?_
    · exact (measurable_fst.const_mul k).neg.exp
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        (hg.comp measurable_snd) measurable_const
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have hf1 : Integrable (fun τ : ℝ => B * k * exp (-(k/2) * τ)) (volume.restrict (Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < k/2)).const_mul (B*k)
    have hf2 : Integrable (fun t : ℝ => exp (-(k/2) * t)) (volume.restrict (Ioi 0)) :=
      exp_neg_integrableOn_Ioi 0 (by linarith : 0 < k/2)
    refine Integrable.mono' (hf1.mul_prod hf2) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun z => ?_)
    simp only [hF, Function.uncurry_def, Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_pos (exp_pos _)]
      have he : exp (-(k*z.1)) ≤ exp (-(k/2) * z.1) * exp (-(k/2) * z.2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have := hB z.2
      calc k * exp (-(k*z.1)) * |g z.2| ≤ k * (exp (-(k/2) * z.1) * exp (-(k/2) * z.2)) * B := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left he hk.le) this (abs_nonneg _)
            positivity
        _ = B * k * exp (-(k/2) * z.1) * exp (-(k/2) * z.2) := by ring
    · simp; positivity
  rw [integral_integral_swap hint]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [hF]
  have : (fun τ => k * exp (-(k*τ)) * (if t ≤ τ then g t else 0)) =
      (Ici t).indicator (fun τ => k * exp (-(k*τ)) * g t) := by
    funext τ; simp [Set.indicator, mem_Ici]
  rw [this, setIntegral_indicator measurableSet_Ici]
  have hs : Ioi (0:ℝ) ∩ Ici t = Ici t := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ici]; constructor
    · exact fun h => h.2
    · intro h; exact ⟨lt_of_lt_of_le (mem_Ioi.mp ht) h, h⟩
  rw [hs, integral_Ici_eq_integral_Ioi, integral_mul_const, tail_exp k t hk]
  ring

lemma lemA (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ t, 0 < t → |g t| ≤ B) (k : ℝ)
    (hk : 0 < k) :
    ∫ τ in Ioi 0, k * exp (-(k*τ)) * (∫ t in (0)..τ, g t) =
      ∫ t in Ioi 0, g t * exp (-(k*t)) := by
  set g' : ℝ → ℝ := fun t => if 0 < t then g t else 0 with hg'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 1 one_pos)
  have key := lemA_bdd g' (Measurable.ite measurableSet_Ioi hg measurable_const) B
    (by intro t; simp only [hg']; split_ifs with h
        · exact hB t h
        · simp [hB0]) k hk
  have e1 : ∫ τ in Ioi 0, k * exp (-(k*τ)) * (∫ t in (0)..τ, g t) =
      ∫ τ in Ioi 0, k * exp (-(k*τ)) * (∫ t in (0)..τ, g' t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    simp only
    congr 1
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Set.uIoc_of_le (le_of_lt hτ)] at hx
    simp [hg', hx.1]
  have e2 : ∫ t in Ioi 0, g t * exp (-(k*t)) = ∫ t in Ioi 0, g' t * exp (-(k*t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht; simp [hg', mem_Ioi.mp ht]
  rw [e1, e2, key]

section Random
open OpRiskInspection.RandomVsPeriodic

lemma exp_neg_le_one' (a : Effort) (ha0 : ∀ t, 0 ≤ a t) (s : ℝ) : exp (-(a s)) ≤ 1 := by
  rw [Real.exp_le_one_iff]; linarith [ha0 s]

lemma ii_expneg (a : Effort) (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) (x y : ℝ) :
    IntervalIntegrable (fun s => exp (-(a s))) volume x y := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
  · exact (ha.neg.exp).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun s => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_one]
    exact exp_neg_le_one' a ha0 s

lemma expCount_bounds (p : Params) (hlam : 0 < p.lam) (a : Effort) (ha : Measurable a)
    (ha0 : ∀ t, 0 ≤ a t) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ expCount p a t ∧ expCount p a t ≤ p.lam * t := by
  unfold expCount
  constructor
  · apply mul_nonneg hlam.le
    exact intervalIntegral.integral_nonneg ht (fun s _ => (exp_pos _).le)
  · apply mul_le_mul_of_nonneg_left _ hlam.le
    have := intervalIntegral.integral_mono_on ht (ii_expneg a ha ha0 0 t)
      (intervalIntegrable_const (c := (1:ℝ))) (fun s _ => exp_neg_le_one' a ha0 s)
    simpa using this

lemma expCount_meas (p : Params) (a : Effort) (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) :
    Measurable (expCount p a) := by
  unfold expCount
  exact (continuous_const.mul
    (intervalIntegral.continuous_primitive (ii_expneg a ha ha0) 0)).measurable

lemma discF_random (p : Params) (hr : 0 < p.r) (v : ℝ) (hv : 0 < v) :
    discF p (randomLaw v) = v / (v + p.r) := by
  unfold discF randomLaw
  rw [int_expMeasure v hv]
  have h := tail_exp (v + p.r) 0 (by linarith)
  have e : ∀ τ : ℝ, v * exp (-(v*τ)) * exp (-(p.r * τ)) =
      v / (v + p.r) * ((v + p.r) * exp (-((v + p.r) * τ))) := by
    intro τ
    rw [show -((v + p.r) * τ) = -(v*τ) + -(p.r*τ) by ring, Real.exp_add]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, h]; simp

lemma effortInt_random (p : Params) (hr : 0 < p.r) (v : ℝ) (hv : 0 < v) (a : Effort)
    (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) (B : ℝ) (hB : ∀ t, a t ≤ B) :
    effortInt p (randomLaw v) a = ∫ t in Ioi 0, a t * exp (-((v + p.r) * t)) := by
  unfold effortInt randomLaw
  rw [int_expMeasure v hv]
  rw [lemA (fun t => a t * exp (-(p.r * t))) (ha.mul (measurable_const.mul measurable_id).neg.exp)
    B ?_ v hv]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only
    rw [show -((v + p.r) * t) = -(p.r*t) + -(v*t) by ring, Real.exp_add]; ring
  · intro t ht
    rw [abs_of_nonneg (mul_nonneg (ha0 t) (exp_pos _).le)]
    have : exp (-(p.r * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    nlinarith [ha0 t, hB t, exp_pos (-(p.r * t))]

lemma Q_eq (p : Params) (v : ℝ) (hv : 0 < v) (hr : 0 < p.r) (a : Effort) (ha : Measurable a)
    (ha0 : ∀ t, 0 ≤ a t) :
    ∫ τ in Ioi 0, (v + p.r) * exp (-((v + p.r)*τ)) * (∫ t in (0)..τ, exp (-(a t))) =
      ∫ t in Ioi 0, exp (-(a t)) * exp (-((v + p.r) * t)) :=
  lemA (fun t => exp (-(a t))) ha.neg.exp 1 (fun t _ => by
    rw [abs_of_pos (exp_pos _)]; exact exp_neg_le_one' a ha0 t) (v + p.r) (by linarith)

lemma penaltyInt_random (p : Params) (hr : 0 < p.r) (v : ℝ) (hv : 0 < v) (a : Effort)
    (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) :
    penaltyInt p (randomLaw v) a =
      p.lam * v / (v + p.r) * ∫ t in Ioi 0, exp (-(a t)) * exp (-((v + p.r) * t)) := by
  unfold penaltyInt randomLaw
  rw [int_expMeasure v hv, ← Q_eq p v hv hr a ha ha0, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro τ _
  simp only [expCount]
  rw [show -((v + p.r) * τ) = -(v*τ) + -(p.r*τ) by ring, Real.exp_add]
  field_simp

lemma lossInt_random (p : Params) (hr : 0 < p.r) (hlam : 0 < p.lam) (v : ℝ) (hv : 0 < v)
    (a : Effort) (ha : Measurable a) (ha0 : ∀ t, 0 ≤ a t) :
    lossInt p (randomLaw v) a =
      p.lam / (v + p.r) * ∫ t in Ioi 0, exp (-(a t)) * exp (-((v + p.r) * t)) := by
  unfold lossInt randomLaw
  rw [int_expMeasure v hv]
  rw [lemA (fun t => expCount p a t * exp (-(p.r * t)))
    ((expCount_meas p a ha ha0).mul (measurable_const.mul measurable_id).neg.exp)
    (p.lam / p.r) ?_ v hv]
  · rw [← Q_eq p v hv hr a ha ha0, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ _
    simp only [expCount]
    rw [show -((v + p.r) * τ) = -(v*τ) + -(p.r*τ) by ring, Real.exp_add]
    field_simp
  · intro t ht
    obtain ⟨h0, h1⟩ := expCount_bounds p hlam a ha ha0 t (le_of_lt ht)
    rw [abs_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
    have hle : p.r * t + 1 ≤ exp (p.r * t) := by
      have := Real.add_one_le_exp (p.r * t); linarith
    have hpos : 0 < exp (p.r * t) := exp_pos _
    have he : exp (-(p.r * t)) = 1 / exp (p.r * t) := by rw [Real.exp_neg]; ring
    rw [he, le_div_iff₀ hr]
    rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
end Random

section RandomOpt
open OpRiskInspection.RandomVsPeriodic

lemma pointwise_strict (c M x₀ : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : (0 < x₀ ∧ M * exp (-x₀) = c) ∨ (x₀ = 0 ∧ M ≤ c)) (x : ℝ) (hx0 : 0 ≤ x)
    (hne : x ≠ x₀) : c*x₀ + M*exp (-x₀) < c*x + M*exp (-x) := by
  rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hMpos : 0 < M := by
      by_contra h; push Not at h
      have : M = 0 := le_antisymm h hM
      rw [this] at h1; linarith
    have hlt : -(x - x₀) + 1 < exp (-(x - x₀)) := Real.add_one_lt_exp (by
      intro h; apply hne; linarith)
    have he : exp (-x) = exp (-x₀) * exp (-(x - x₀)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hpos : 0 < M * exp (-x₀) := mul_pos hMpos (exp_pos _)
    have := mul_lt_mul_of_pos_left hlt hpos
    nlinarith
  · subst h0
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
    have hlt : -x + 1 < exp (-x) := Real.add_one_lt_exp (by linarith)
    simp only [mul_zero, neg_zero, Real.exp_zero, zero_add, mul_one]
    by_cases hMc : M = c
    · subst hMc
      nlinarith [mul_lt_mul_of_pos_left hlt hc]
    · have : M < c := lt_of_le_of_ne h1 hMc
      nlinarith [mul_le_mul_of_nonneg_left hlt.le hM]

lemma pointwise_le (c M x₀ : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hx : (0 < x₀ ∧ M * exp (-x₀) = c) ∨ (x₀ = 0 ∧ M ≤ c)) (x : ℝ) (hx0 : 0 ≤ x) :
    c*x₀ + M*exp (-x₀) ≤ c*x + M*exp (-x) := by
  by_cases h : x = x₀
  · rw [h]
  · exact (pointwise_strict c M x₀ hc hM hx x hx0 h).le

lemma intOn_bdd_exp (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ t, |g t| ≤ B) (k : ℝ)
    (hk : 0 < k) : IntegrableOn (fun t => g t * exp (-(k*t))) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => B * exp (-k * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hk).const_mul B
  refine Integrable.mono' hi ?_ ?_
  · exact (hg.mul ((measurable_const.mul measurable_id).neg.exp)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), neg_mul]
    exact mul_le_mul_of_nonneg_right (hB t) (exp_pos _).le

lemma agent_random (p : Params) (hp : Standing p) (v : ℝ) (hv : 0 < v) (P : ℝ)
    (a : Effort) (ha : Admissible a) :
    agentPayoff p (randomLaw v) a P 0 =
      -((v + p.r) / p.r) * ∫ t in Ioi 0,
        (p.c * a t + (P * p.lam * v / (v + p.r)) * exp (-(a t))) * exp (-((v + p.r) * t)) := by
  obtain ⟨ham, ha0, B, hB⟩ := ha
  have hr := hp.hr
  unfold agentPayoff
  rw [discF_random p hr v hv, effortInt_random p hr v hv a ham ha0 B hB,
    penaltyInt_random p hr v hv a ham ha0]
  have hk : 0 < v + p.r := by linarith
  have i1 := intOn_bdd_exp a ham B (fun t => by rw [abs_of_nonneg (ha0 t)]; exact hB t)
    (v + p.r) hk
  have i2 := intOn_bdd_exp (fun t => exp (-(a t))) ham.neg.exp 1
    (fun t => by rw [abs_of_pos (exp_pos _)]; exact exp_neg_le_one' a ha0 t) (v + p.r) hk
  have e : ∫ t in Ioi 0,
        (p.c * a t + (P * p.lam * v / (v + p.r)) * exp (-(a t))) * exp (-((v + p.r) * t)) =
      p.c * (∫ t in Ioi 0, a t * exp (-((v + p.r) * t))) +
      (P * p.lam * v / (v + p.r)) * ∫ t in Ioi 0, exp (-(a t)) * exp (-((v + p.r) * t)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
      (i2.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _; simp only; ring
  rw [e]
  have h1 : 1 - v / (v + p.r) = p.r / (v + p.r) := by field_simp; ring
  rw [h1]
  field_simp
  ring

lemma admissible_const (x₀ : ℝ) (hx : 0 ≤ x₀) : Admissible (fun _ => x₀) :=
  ⟨measurable_const, fun _ => hx, x₀, fun _ => le_rfl⟩
end RandomOpt

end RVCore

open OpRiskInspection.RandomVsPeriodic

namespace RVMain

lemma agent_w (p : Params) (F : MeasureTheory.Measure ℝ) (a : Effort) (P w : ℝ) :
    agentPayoff p F a P w = w / p.r + agentPayoff p F a P 0 := by
  unfold agentPayoff; ring

lemma principal_eq (p : Params) (hr : p.r ≠ 0) (K v : ℝ) (F : MeasureTheory.Measure ℝ)
    (a : Effort) (P w : ℝ) :
    principalPayoff p K v F a P w =
      reducedPayoff p K v F a + p.pibar - agentPayoff p F a P w := by
  unfold principalPayoff reducedPayoff agentPayoff mubar
  rw [show (p.mu - p.r * p.pibar) / p.r = p.mu / p.r - p.pibar by field_simp]
  ring

lemma psiR_le (z x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hz : 0 < z) :
    psiR z ≤ z * x - Real.log x := by
  unfold psiR
  have hl := Real.log_le_sub_one_of_pos hx0
  split_ifs with h
  · nlinarith
  · have := Real.log_le_sub_one_of_pos (mul_pos hz hx0)
    rw [Real.log_mul hz.ne' hx0.ne'] at this
    linarith

lemma psiR_le_self (z : ℝ) (hz : 0 < z) : psiR z ≤ z := by
  have := psiR_le z 1 one_pos le_rfl hz
  simpa using this

lemma s_eq (r v : ℝ) (hr : 0 < r) (hv : 0 < v) : (r / v) / (1 + r / v) = r / (r + v) := by
  field_simp; ring

lemma hk_eq (p : Params) (hc : 0 < p.c) (K v : ℝ) :
    p.c * ((K * p.r / p.c) * hInsp (p.r / v)) = K * p.r / (Real.exp (p.r / v) - 1) := by
  unfold hInsp; field_simp

lemma V0R_eq (p : Params) (hp : Standing p) (K v : ℝ) (hv : 0 < v) :
    V0R p K v = (mubar p - p.c * (betaN p * ((p.r / v) / (1 + p.r / v)) +
      (K * p.r / p.c) * hInsp (p.r / v))) / p.r := by
  have hr := hp.hr; have hc := hp.hc
  unfold V0R
  rw [s_eq p.r v hr hv]
  unfold betaN hInsp
  have : Real.exp (p.r / v) - 1 ≠ 0 := by
    have : 1 < Real.exp (p.r / v) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  field_simp
  ring

lemma VbarR_eq (p : Params) (hp : Standing p) (K v P : ℝ) (hv : 0 < v) (hP : 0 < P) :
    VbarR p K v P = (mubar p - p.c * (betaN p * ((p.r / v) / (1 + p.r / v)) *
      (p.c * (p.r + v) / (P * p.lam * v)) - Real.log (p.c * (p.r + v) / (P * p.lam * v)) +
      (K * p.r / p.c) * hInsp (p.r / v))) / p.r := by
  have hr := hp.hr; have hc := hp.hc; have hl := hp.hlam
  unfold VbarR
  have hinv : P * p.lam / p.c * (v / (p.r + v)) = (p.c * (p.r + v) / (P * p.lam * v))⁻¹ := by
    field_simp
  rw [hinv, Real.log_inv, s_eq p.r v hr hv]
  unfold betaN hInsp
  have : Real.exp (p.r / v) - 1 ≠ 0 := by
    have : 1 < Real.exp (p.r / v) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  field_simp
  ring

lemma agent_nonpos (p : Params) (hp : Standing p) (v : ℝ) (hv : 0 < v) (P : ℝ) (hP : 0 ≤ P)
    (a : Effort) (ha : Admissible a) : agentPayoff p (randomLaw v) a P 0 ≤ 0 := by
  rw [RVCore.agent_random p hp v hv P a ha]
  have hr := hp.hr
  have hint : 0 ≤ ∫ t in Set.Ioi 0,
      (p.c * a t + (P * p.lam * v / (v + p.r)) * Real.exp (-(a t))) *
        Real.exp (-((v + p.r) * t)) := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro t _
    have := ha.2.1 t
    have : 0 ≤ P * p.lam * v / (v + p.r) := by
      have := hp.hlam; positivity
    have := hp.hc
    positivity
  have : 0 ≤ (v + p.r) / p.r := by positivity
  nlinarith

end RVMain

open RVMain in
theorem solution (p : Params) (hp : Standing p) (K : ℝ) (hK : 0 < K) :
    (∀ x, Achievable p K randomLaw x → ∃ ε, 0 < ε ∧
      x ≤ (mubar p - p.c * (costR (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r) ∧
    (∀ ε, 0 < ε → Achievable p K randomLaw
      ((mubar p - p.c * (costR (betaN p) ε + (K * p.r / p.c) * hInsp ε)) / p.r)) := by
  have hr := hp.hr; have hc := hp.hc; have hl := hp.hlam
  have hβ : 0 < betaN p := by unfold betaN; have := hp.hL; positivity
  constructor
  · rintro x ⟨v, P, w, a, hv, hP, hw, hopt, hpart, rfl⟩
    refine ⟨p.r / v, by positivity, ?_⟩
    have hle : principalPayoff p K v (randomLaw v) a P w ≤ reducedPayoff p K v (randomLaw v) a := by
      rw [principal_eq p hr.ne']; linarith
    refine le_trans hle ?_
    have hs : 0 < betaN p * ((p.r / v) / (1 + p.r / v)) := by positivity
    obtain ⟨h1, h2, h3⟩ := OpRiskInspection.RandomVsPeriodic.random_regimes p hp K v P hK hv hP a hopt
    by_cases hPc : p.c / p.lam < P
    · by_cases hvR : vR p P < v
      · rw [h1 hPc hvR, VbarR_eq p hp K v P hv (lt_of_le_of_lt (by positivity) hPc)]
        apply div_le_div_of_nonneg_right _ hr.le
        have hPl : p.c < P * p.lam := by rwa [div_lt_iff₀ hl] at hPc
        have hX0 : 0 < p.c * (p.r + v) / (P * p.lam * v) := by
          have : 0 < P := lt_of_le_of_lt (by positivity) hPc
          positivity
        have hX1 : p.c * (p.r + v) / (P * p.lam * v) ≤ 1 := by
          unfold vR at hvR
          rw [div_lt_iff₀ (by linarith)] at hvR
          rw [div_le_one (by have : 0 < P := lt_of_le_of_lt (by positivity) hPc; positivity)]
          nlinarith
        have := psiR_le _ _ hX0 hX1 hs
        unfold costR
        nlinarith
      · rw [h2 hPc (not_lt.mp hvR), V0R_eq p hp K v hv]
        apply div_le_div_of_nonneg_right _ hr.le
        have := psiR_le_self _ hs
        unfold costR
        nlinarith
    · rw [h3 (not_lt.mp hPc), V0R_eq p hp K v hv]
      apply div_le_div_of_nonneg_right _ hr.le
      have := psiR_le_self _ hs
      unfold costR
      nlinarith
  · intro ε hε
    set v := p.r / ε with hvdef
    have hv : 0 < v := by positivity
    have hrv : p.r / v = ε := by rw [hvdef]; field_simp
    set z := betaN p * (ε / (1 + ε)) with hz
    have hzpos : 0 < z := by positivity
    by_cases hz1 : z ≤ 1
    · -- zero penalty, zero effort
      have hopt := ((OpRiskInspection.RandomVsPeriodic.lemma_3 p hp).2 v 0 hv le_rfl
        (by positivity)).1
      have hA0 : agentPayoff p (randomLaw v) (fun _ => 0) 0 0 = 0 := by
        unfold agentPayoff effortInt penaltyInt; simp
      refine ⟨v, 0, p.r * p.pibar, fun _ => 0, hv, le_rfl, by have := hp.hpibar; positivity,
        hopt, ?_, ?_⟩
      · rw [agent_w, hA0]; field_simp; linarith
      · rw [principal_eq p hr.ne', agent_w, hA0,
          ((OpRiskInspection.RandomVsPeriodic.random_regimes p hp K v 0 hK hv le_rfl _ hopt).2.2
            (by positivity)), V0R_eq p hp K v hv, hrv]
        unfold costR psiR
        rw [if_pos hz1]
        field_simp
        ring
    · push Not at hz1
      set P := p.c * (p.r + v) * z / (p.lam * v) with hPdef
      have hP0 : 0 < P := by positivity
      have hβε : 1 < betaN p * ε := by
        have : ε / (1 + ε) < ε := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        nlinarith
      have hX : p.c / (P * p.lam) * ((p.r + v) / v) = 1 / z := by
        rw [hPdef]; field_simp
      have hPc : p.c / p.lam < P := by
        rw [div_lt_iff₀ hl, hPdef]
        have hzv : (p.r + v) * z = betaN p * p.r := by
          rw [hz, hvdef]; field_simp; ring
        rw [show p.c * (p.r + v) * z / (p.lam * v) * p.lam = p.c * ((p.r + v) * z) / v by
          field_simp, hzv, hvdef]
        field_simp
        nlinarith
      obtain ⟨a₀, ha₀, hexp, hopt, _, hiff⟩ :=
        (OpRiskInspection.RandomVsPeriodic.lemma_3 p hp).1 v P hv hPc
      rw [hX, min_eq_left (by rw [div_le_one hzpos]; linarith)] at hexp
      have ha₀pos : 0 < a₀ := by
        by_contra h
        have : a₀ = 0 := le_antisymm (not_lt.mp h) ha₀
        rw [this] at hexp
        simp at hexp
        linarith
      have hvR := hiff.mp ha₀pos
      have hneg := agent_nonpos p hp v hv P hP0.le (fun _ => a₀) hopt.1
      refine ⟨v, P, p.r * (p.pibar - agentPayoff p (randomLaw v) (fun _ => a₀) P 0), (fun _ => a₀),
        hv, hP0.le, by have := hp.hpibar; nlinarith, hopt, ?_, ?_⟩
      · rw [agent_w]; field_simp; ring_nf; rfl
      · rw [principal_eq p hr.ne', agent_w,
          ((OpRiskInspection.RandomVsPeriodic.random_regimes p hp K v P hK hv hP0.le _ hopt).1
            hPc hvR), VbarR_eq p hp K v P hv hP0, hrv]
        have hXz : p.c * (p.r + v) / (P * p.lam * v) = 1 / z := by
          rw [hPdef]; field_simp
        rw [hXz]
        unfold costR psiR
        rw [if_neg (not_le.mpr hz1), one_div, Real.log_inv]
        rw [← hz]
        field_simp
        ring
