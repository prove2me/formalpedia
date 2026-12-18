-- Prove2me | solution 1 for RobustTrust.regular_problem_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:18:18.746008+00:00
-- url     : https://prove2.me/submissions/dca6c559-e05c-4f0f-b289-4b2e657bc464

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RegEx
open RobustTrust

variable {Ω : Type} [Fintype Ω]

instance : CompactSpace (Belief Ω) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Ω)

noncomputable abbrev scoreD (Ω : Type) [Fintype Ω] : DecisionProblem Ω where
  Θ := Unit
  A := Belief Ω
  f := fun _ => Measure.dirac ()
  u := fun a ω _ => 2 * a.1 ω - ∑ ω', a.1 ω' ^ 2

lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma cont_u (ω : Ω) : Continuous (fun a : Belief Ω => 2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) :=
  (continuous_const.mul (cont_coord ω)).sub
    (continuous_finsetSum _ (fun ω' _ => (cont_coord ω').pow 2))

lemma cont_sq (μ : Belief Ω) : Continuous (fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2) :=
  continuous_finsetSum _ (fun ω _ => ((cont_coord ω).sub continuous_const).pow 2)

lemma payoffProfile_eq (σ : PrivStrat (scoreD Ω)) (ω : Ω) :
    payoffProfile (scoreD Ω) σ ω = ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ.1 ()) := by
  unfold payoffProfile
  show ∫ θ, ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ.1 θ) ∂(Measure.dirac ()) = _
  rw [integral_dirac]

lemma integrable_of_cont (ν : Measure (Belief Ω)) [IsFiniteMeasure ν] (g : Belief Ω → ℝ)
    (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

lemma privPayoff_eq (σ : PrivStrat (scoreD Ω)) (μ : Belief Ω) :
    privPayoff (scoreD Ω) σ μ = ∑ ω, μ.1 ω ^ 2 - ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  unfold privPayoff dot
  simp_rw [payoffProfile_eq]
  have hsum : ∑ ω, μ.1 ω = 1 := μ.2.2
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · rw [show ∑ ω, μ.1 ω ^ 2 = ∫ _a : Belief Ω, ∑ ω, μ.1 ω ^ 2 ∂(σ.1 ()) by simp]
    rw [← integral_sub]
    · congr 1; funext a
      have : ∑ ω, μ.1 ω * (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2)
          = 2 * ∑ ω, μ.1 ω * a.1 ω - (∑ ω, μ.1 ω) * ∑ ω', a.1 ω' ^ 2 := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; funext ω; ring
      rw [this, hsum]
      have : ∑ ω, (a.1 ω - μ.1 ω) ^ 2 = ∑ ω, a.1 ω ^ 2 - 2 * ∑ ω, μ.1 ω * a.1 ω + ∑ ω, μ.1 ω ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1; funext ω; ring
      rw [this]; ring
    · exact integrable_const _
    · exact integrable_of_cont _ _ (cont_sq μ)
  · intro ω _
    exact integrable_of_cont _ _ (continuous_const.mul (cont_u ω))

/-- The truthful strategy `δ_μ`. -/
noncomputable def truth (μ : Belief Ω) : PrivStrat (scoreD Ω) :=
  ⟨Kernel.const Unit (Measure.dirac μ), by infer_instance⟩

lemma truth_payoff (μ : Belief Ω) : privPayoff (scoreD Ω) (truth μ) μ = ∑ ω, μ.1 ω ^ 2 := by
  rw [privPayoff_eq]
  have : (truth μ).1 () = Measure.dirac μ := rfl
  rw [this, integral_dirac]; simp

lemma bo_ae (σ : PrivStrat (scoreD Ω)) (μ : Belief Ω) (h : IsBayesOptimal (scoreD Ω) μ σ) :
    ∀ᵐ a ∂(σ.1 ()), a = μ := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  have h1 := h (truth μ)
  rw [truth_payoff, privPayoff_eq] at h1
  have hnn : 0 ≤ᵐ[σ.1 ()] fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2 :=
    Filter.Eventually.of_forall (fun a => Finset.sum_nonneg (fun ω _ => sq_nonneg _))
  have hint : Integrable (fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2) (σ.1 ()) :=
    integrable_of_cont _ _ (cont_sq μ)
  have h0 : ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae hnn)
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  filter_upwards [this] with a ha
  have hz : ∑ ω, (a.1 ω - μ.1 ω) ^ 2 = 0 := ha
  apply Subtype.ext; funext ω
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => sq_nonneg (a.1 ω - μ.1 ω))).1 hz ω
    (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

theorem main [Nonempty Ω] : ∃ D : DecisionProblem Ω, D.IsAdmissible ∧ IsRegular D := by
  classical
  refine ⟨scoreD Ω, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact ⟨⟨Pi.single ω₀ 1, fun ω => by by_cases h : ω = ω₀ <;> simp [h, Pi.single_apply],
      by simp [Pi.single_apply]⟩⟩
  · intro ω; show IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · intro ω
    show Measurable (fun p : Belief Ω × Unit => 2 * p.1.1 ω - ∑ ω', p.1.1 ω' ^ 2)
    exact ((cont_u ω).comp continuous_fst).measurable
  · intro ω θ; exact cont_u ω
  · intro ω; exact Integrable.of_finite
  · intro μ σ σ' h h'
    funext ω
    rw [payoffProfile_eq, payoffProfile_eq]
    have e1 : ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ.1 ())
        = ∫ _a : Belief Ω, (2 * μ.1 ω - ∑ ω', μ.1 ω' ^ 2) ∂(σ.1 ()) :=
      integral_congr_ae (by filter_upwards [bo_ae σ μ h] with a ha; rw [ha])
    have e2 : ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ'.1 ())
        = ∫ _a : Belief Ω, (2 * μ.1 ω - ∑ ω', μ.1 ω' ^ 2) ∂(σ'.1 ()) :=
      integral_congr_ae (by filter_upwards [bo_ae σ' μ h'] with a ha; rw [ha])
    rw [e1, e2]
    have h1 := σ.2; have h2 := σ'.2
    haveI : IsProbabilityMeasure (σ.1 ()) := h1.isProbabilityMeasure ()
    haveI : IsProbabilityMeasure (σ'.1 ()) := h2.isProbabilityMeasure ()
    simp
  · intro σ μ μ' _ _ hne h h'
    have hσ := σ.2
    haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
    obtain ⟨a, ha, ha'⟩ := ((bo_ae σ μ h).and (bo_ae σ μ' h')).exists
    exact hne (ha.symm.trans ha')

end RegEx

theorem solution {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    ∃ D : RobustTrust.DecisionProblem Ω, D.IsAdmissible ∧ RobustTrust.IsRegular D :=
  RegEx.main
