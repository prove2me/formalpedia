-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_hessian_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:31:44.482122+00:00
-- url     : https://prove2.me/submissions/707eeece-5e23-41b1-8785-ed27190114e9

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_ba.hex_58.Thm_GMCPBandit_Regret_random_sample_concentration
import Theorems.hex_22.hex_91.Thm_GMCPBandit_Regret_glm_score_mean_zero
import Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma rsh_abs_dot_le {d : ℕ} (x v : Fin d → ℝ) (xmax : ℝ) (hx : ∀ j, |x j| ≤ xmax) :
    |x ⬝ᵥ v| ≤ xmax * l1 v := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

/-- `f` modified to `0` off the support interval. -/
private noncomputable def rshPhi (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (r η : ℝ) : ℝ :=
  by classical exact if r ∈ Set.Icc (-Rmax) Rmax then negLogDens g r η else 0

private lemma rsh_measurable_phi (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax) :
    Measurable (Function.uncurry (rshPhi g Rmax)) := by
  classical
  unfold rshPhi
  refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ measurable_const
  exact (Real.measurable_log.comp hglm.measurable_g).neg

private lemma rsh_phi_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) :
    rshPhi g Rmax r = fun η => negLogDens g r η := by
  funext η; simp [rshPhi, hr]

private lemma rsh_phi_off (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∉ Set.Icc (-Rmax) Rmax) :
    rshPhi g Rmax r = fun _ => 0 := by
  funext η; simp [rshPhi, hr]

private lemma rsh_measurable_d1 (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    Measurable (fun p : ℝ × ℝ => deriv (rshPhi g Rmax p.1) p.2) := by
  refine measurable_deriv_param (rshPhi g Rmax) (rsh_measurable_phi ν g Rmax hglm) ?_
  intro r
  by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
  · rw [rsh_phi_eq g Rmax r hr]
    exact ((hA5.2.2.2 r hr).1).differentiable (by simp)
  · rw [rsh_phi_off g Rmax r hr]; exact differentiable_const _

private lemma rsh_measurable_d2 (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    Measurable (fun p : ℝ × ℝ => deriv (fun η => deriv (rshPhi g Rmax p.1) η) p.2) := by
  refine measurable_deriv_param (fun r η => deriv (rshPhi g Rmax r) η)
    (rsh_measurable_d1 ν g Rmax b xmax σ σ2 σ3 hglm hA5) ?_
  intro r
  by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
  · rw [rsh_phi_eq g Rmax r hr]
    have h := (hA5.2.2.2 r hr).1
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (fun η => negLogDens g r η)) := by
      have := h.iterate_deriv 1
      simpa using this
    exact this.differentiable (by simp)
  · rw [rsh_phi_off g Rmax r hr]; simp

private lemma rsh_d1_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    deriv (rshPhi g Rmax r) η = deriv (fun η => negLogDens g r η) η := by
  rw [rsh_phi_eq g Rmax r hr]

private lemma rsh_d2_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    deriv (fun η => deriv (rshPhi g Rmax r) η) η =
      iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  rw [rsh_phi_eq g Rmax r hr, iteratedDeriv_succ, iteratedDeriv_one]

private lemma rsh_d2_nonneg (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    0 ≤ iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  have hcd := (hA5.2.2.2 r hr).1
  have hcv := (hA5.2.2.2 r hr).2.1
  have hmono := hcv.monotoneOn_deriv (fun x _ => (hcd.differentiable (by simp)) x)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (monotoneOn_univ.mp hmono).deriv_nonneg

private lemma rsh_isProb {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) : IsProbabilityMeasure PX := by
  rw [← hprim.law_X 1 le_rfl]
  exact Measure.isProbabilityMeasure_map (hprim.measurable_X 1 le_rfl).aemeasurable

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (hU : MeasurableSet (optRegion 𝒳 ν g β h k)) (ξ : Fin d → ℝ) (hξ : l1 ξ ≤ b) (i l : Fin d) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ)
    (m : ℝ) (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * (σ2 * xmax ^ 2)) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ i l)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * (σ2 * xmax ^ 2) ^ 2))) := by
  classical
  obtain ⟨hxmax, -, -, -, hb, hdom, -, -, -⟩ := hA1
  have hσ2 : 0 < σ2 := hA5.2.1
  have hPX := rsh_isProb P 𝒳 PX ν g β Rmax X R V A hprim
  set U := optRegion 𝒳 ν g β h k with hUdef
  have hU𝒳 : U ⊆ 𝒳 := fun x hx => hx.1
  set φ : (Fin d → ℝ) × ℝ → ℝ := fun p =>
    (if p.1 ∈ U then 1 else 0) * deriv (fun η => deriv (rshPhi g Rmax p.2) η) (p.1 ⬝ᵥ ξ) *
      p.1 i * p.1 l with hφdef
  have hφm : Measurable φ := by
    refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_
    · exact Measurable.ite (measurable_fst hU) measurable_const measurable_const
    · exact (rsh_measurable_d2 ν g Rmax b xmax σ σ2 σ3 hglm hA5).comp
        (measurable_snd.prodMk ((continuous_fst.dotProduct continuous_const).measurable))
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply l).comp measurable_fst
  have hdot : ∀ x ∈ 𝒳, |x ⬝ᵥ ξ| ≤ b * xmax := fun x hx => by
    have := rsh_abs_dot_le x ξ xmax (hdom x hx)
    nlinarith
  have hd2bd : ∀ r η, |η| ≤ b * xmax → |deriv (fun η => deriv (rshPhi g Rmax r) η) η| ≤ σ2 := by
    intro r η hη
    by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
    · rw [rsh_d2_eq g Rmax r hr, abs_of_nonneg (rsh_d2_nonneg g Rmax b xmax σ σ2 σ3 hA5 r hr η)]
      exact ((hA5.2.2.2 r hr).2.2 η hη).2.1.le
    · rw [rsh_phi_off g Rmax r hr]; simp [hσ2.le]
  have hφbd : ∀ p, |φ p| ≤ σ2 * xmax ^ 2 := by
    intro p
    by_cases hx : p.1 ∈ U
    · have hx𝒳 := hU𝒳 hx
      simp only [hφdef, hx, if_true, one_mul, abs_mul]
      have h1 := hd2bd p.2 _ (hdot p.1 hx𝒳)
      have h2 := hdom p.1 hx𝒳 i
      have h3 := hdom p.1 hx𝒳 l
      have := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hσ2.le) h3 (abs_nonneg _)
        (by positivity)
      nlinarith
    · simp [hφdef, hx]; positivity
  have hmean : ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX =
      (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ i l := by
    have hinner : ∀ x, ∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν =
        U.indicator (fun x => (∫ r, iteratedDeriv 2 (fun η => negLogDens g r η) (x ⬝ᵥ ξ) *
          g r (x ⬝ᵥ β k) ∂ν) * x i * x l) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hae : ∀ᵐ r ∂ν, φ (x, r) * g r (x ⬝ᵥ β k) =
            (iteratedDeriv 2 (fun η => negLogDens g r η) (x ⬝ᵥ ξ) * g r (x ⬝ᵥ β k)) *
              (x i * x l) := by
          have : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
          filter_upwards [this] with r hr
          simp only [hφdef, hx, if_true, one_mul, rsh_d2_eq g Rmax r hr]
          ring
        rw [integral_congr_ae hae, integral_mul_const]; ring
      · rw [Set.indicator_of_notMem hx]; simp [hφdef, hx]
    simp_rw [hinner]
    rw [integral_indicator hU]
    unfold condHessian
    rw [← hUdef]
    by_cases h0 : (PX U).toReal = 0
    · rw [h0, zero_mul]
      have : PX U = 0 := by
        rcases ENNReal.toReal_eq_zero_iff _ |>.mp h0 with h | h
        · exact h
        · exact absurd h (measure_ne_top PX U)
      exact setIntegral_measure_zero _ this
    · field_simp
  have hM : 0 < σ2 * xmax ^ 2 := by positivity
  have key := random_sample_concentration P 𝒳 PX ν g β Rmax X R V A hglm hprim k t0 ht0 φ hφm
    (σ2 * xmax ^ 2) hM hφbd T m hm τ hτ hτm
  rw [hmean] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq]
  have : ∀ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T, φ (X s ω, R s ω k) =
      U.indicator (fun _ => (1 : ℝ)) (X s ω) *
        iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * X s ω i * X s ω l := by
    intro s hs
    rw [Set.indicator_apply]
    have hs1 : 1 ≤ s := by
      unfold randomSet at hs; simp only [Finset.mem_filter, Finset.mem_Icc] at hs; exact hs.1.1
    have hr : R s ω k ∈ Set.Icc (-Rmax) Rmax := abs_le.mp (hprim.reward_bounded s hs1 ω k)
    simp only [hφdef, rsh_d2_eq g Rmax _ hr]
  have hsum : ∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
      (φ (X s ω, R s ω k) - (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ i l) =
      ∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
      (U.indicator (fun _ => (1 : ℝ)) (X s ω) *
        iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * X s ω i * X s ω l -
        (PX U).toReal * condHessian 𝒳 PX ν g β h k ξ i l) :=
    Finset.sum_congr rfl fun s hs => by rw [this s hs]
  rw [hsum]

