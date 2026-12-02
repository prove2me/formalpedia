-- Prove2me | solution 1 for PosteriorSamplingRL.Regret.lemma1_posterior_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:36:04.136511+00:00
-- url     : https://prove2.me/submissions/5e90d2d2-13c7-4999-bf99-8c0cf855bb73

import Mathlib
import Definitions.hex_94.hex_74.Def_PosteriorSamplingRL_Regret_Run

open MeasureTheory ProbabilityTheory

namespace PosteriorSamplingRL.Regret.AuxL1

open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

/-- Pull-out: `∫ Y f = ∫ Y E[f|m]` for a bounded `m`-measurable `Y`. -/
lemma integral_mul_condExp {Ω : Type} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {Y f : Ω → ℝ} (hY : StronglyMeasurable[m] Y) (c : ℝ)
    (hYb : ∀ ω, ‖Y ω‖ ≤ c) (hf : Integrable f μ) :
    ∫ ω, Y ω * f ω ∂μ = ∫ ω, Y ω * (μ[f|m]) ω ∂μ := by
  have h1 : ∫ ω, (μ[Y * f|m]) ω ∂μ = ∫ ω, (Y * f) ω ∂μ := integral_condExp hm
  rw [show (fun ω => Y ω * f ω) = Y * f from rfl, ← h1]
  apply integral_congr_ae
  exact condExp_stronglyMeasurable_mul_of_bound hm hY hf c (ae_of_all _ hYb)

lemma measurable_sel_apply {Ω : Type} [MeasurableSpace Ω] {sel : Θ → Policy S A τ}
    (hsel : Measurable sel) {M : Ω → Θ} (hM : Measurable M) {s : Ω → Fin S} (hs : Measurable s)
    (j : Fin τ) : Measurable fun ω => sel (M ω) (s ω) j := by
  have h : Measurable fun p : Policy S A τ × Fin S => p.1 p.2 j :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_id)
  exact h.comp ((hsel.comp hM).prodMk hs)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_hist (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.hist k) := by
  unfold PSRLRun.hist histOf
  apply measurable_pi_lambda
  intro l
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_lambda _ fun j => R.measurable_st l j
  · exact measurable_pi_lambda _ fun j =>
      measurable_sel_apply hsel (R.measurable_Msamp l) (R.measurable_st l j.castSucc) j
  · exact measurable_pi_lambda _ fun j => R.measurable_rw l j

lemma histSigma_le_before (R : PSRLRun F ρ f sel μ) (k : ℕ) :
    R.histSigma k ≤ beforeSigma sel R.Mstar R.Msamp R.st R.rw k := le_sup_right

lemma before_le (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    beforeSigma sel R.Mstar R.Msamp R.st R.rw k ≤ ‹MeasurableSpace Ω› := by
  refine sup_le (sup_le (R.measurable_Mstar.comap_le) ?_) (measurable_hist R hsel k).comap_le
  exact iSup₂_le fun l _ => (R.measurable_Msamp l).comap_le

lemma integrable_indicator_one {s : Set Ω} [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hs

/-- Rectangles: `P(M_k ∈ B, H_{t_k} ∈ C) = P(M* ∈ B, H_{t_k} ∈ C)`. -/
lemma rect_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ)
    {B : Set Θ} (hB : MeasurableSet B) {C : Set (Hist S A τ k)} (hC : MeasurableSet C) :
    μ ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
  have hH := measurable_hist R hsel k
  set Y : Ω → ℝ := (R.hist k ⁻¹' C).indicator fun _ => (1 : ℝ) with hYdef
  have hYm : StronglyMeasurable[R.histSigma k] Y := by
    apply StronglyMeasurable.indicator stronglyMeasurable_const
    exact ⟨C, hC, rfl⟩
  have hYb : ∀ ω, ‖Y ω‖ ≤ 1 := by
    intro ω; simp only [hYdef, Set.indicator]; split_ifs <;> simp
  have hMs : MeasurableSet (R.Msamp k ⁻¹' B) := R.measurable_Msamp k hB
  have hMst : MeasurableSet (R.Mstar ⁻¹' B) := R.measurable_Mstar hB
  have e1 : ∀ (M : Ω → Θ), MeasurableSet (M ⁻¹' B) →
      μ.real ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
        = ∫ ω, Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro M hM
    have : (fun ω => Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω)
        = ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)).indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp only [hYdef, Set.indicator, Set.mem_preimage, Set.mem_prod]
      split_ifs <;> simp_all
    have hmeas : MeasurableSet ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
      rw [Set.mk_preimage_prod]; exact hM.inter (hH hC)
    rw [this, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  have hbefore := before_le R hsel k
  have hYm' : StronglyMeasurable[beforeSigma sel R.Mstar R.Msamp R.st R.rw k] Y :=
    hYm.mono (histSigma_le_before R k)
  have step1 := integral_mul_condExp hbefore hYm' 1 hYb (integrable_indicator_one (μ := μ) hMs)
  have step2 := integral_mul_condExp (hH.comap_le) hYm 1 hYb (integrable_indicator_one (μ := μ) hMst)
  have hps := R.post_sample k B hB
  have eqv : ∫ ω, Y ω * (μ[(R.Msamp k ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
        beforeSigma sel R.Mstar R.Msamp R.st R.rw k]) ω ∂μ
      = ∫ ω, Y ω * (μ[(R.Mstar ⁻¹' B).indicator (fun _ => (1 : ℝ)) | R.histSigma k]) ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hps] with ω hω
    rw [hω]; rfl
  have hreal : μ.real ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ.real ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
    rw [e1 _ hMs, e1 _ hMst, step1, eqv, ← step2]
  simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff, measure_ne_top] using hreal

/-- The joint law of `(M_k, H_{t_k})` equals that of `(M*, H_{t_k})`. -/
lemma law_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ) :
    μ.map (fun ω => (R.Msamp k ω, R.hist k ω)) = μ.map (fun ω => (R.Mstar ω, R.hist k ω)) := by
  have hH := measurable_hist R hsel k
  have m1 : Measurable fun ω => (R.Msamp k ω, R.hist k ω) := (R.measurable_Msamp k).prodMk hH
  have m2 : Measurable fun ω => (R.Mstar ω, R.hist k ω) := R.measurable_Mstar.prodMk hH
  have : IsProbabilityMeasure (μ.map fun ω => (R.Msamp k ω, R.hist k ω)) :=
    Measure.isProbabilityMeasure_map m1.aemeasurable
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, C, hC, rfl⟩
    rw [Measure.map_apply m1 (hB.prod hC), Measure.map_apply m2 (hB.prod hC)]
    exact rect_eq R hsel k hB hC
  · rw [Measure.map_apply m1 MeasurableSet.univ, Measure.map_apply m2 MeasurableSet.univ]
    simp

end PosteriorSamplingRL.Regret.AuxL1

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxL1

theorem solution (S A τ : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hτ : 1 ≤ τ)
    (Θ : Type) [MeasurableSpace Θ] (F : MDPFamily S A Θ) (ρ : Fin S → ℝ) (hρ : IsDist ρ)
    (f : Measure Θ) (sel : Θ → Policy S A τ) (hsel : ∀ θ, IsOptimal F θ (sel θ))
    (hsel_meas : Measurable sel)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : PSRLRun F ρ f sel μ) (k : ℕ) (g : Θ × Hist S A τ k → ℝ) (hg : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    μ[fun ω => g (R.Mstar ω, R.hist k ω) | R.histSigma k]
      =ᵐ[μ] μ[fun ω => g (R.Msamp k ω, R.hist k ω) | R.histSigma k] := by
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hH := measurable_hist R hsel_meas k
  have hm : R.histSigma k ≤ ‹MeasurableSpace Ω› := hH.comap_le
  have m1 : Measurable fun ω => (R.Msamp k ω, R.hist k ω) := (R.measurable_Msamp k).prodMk hH
  have m2 : Measurable fun ω => (R.Mstar ω, R.hist k ω) := R.measurable_Mstar.prodMk hH
  have hlaw := law_eq R hsel_meas k
  have hint : ∀ (M : Ω → Θ), Measurable M →
      Integrable (fun ω => g (M ω, R.hist k ω)) μ := by
    intro M hM
    refine Integrable.of_bound (C := Cg) (hg.comp (hM.prodMk hH)).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hCg _
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (hint _ R.measurable_Mstar)
  · intro s _ _; exact integrable_condExp.integrableOn
  · intro s hs _
    rw [setIntegral_condExp hm (hint _ (R.measurable_Msamp k)) hs]
    obtain ⟨C, hC, rfl⟩ := hs
    -- integrals of `g · 1_C(H)` agree since the joint laws agree
    set g' : Θ × Hist S A τ k → ℝ := fun x => C.indicator (fun _ => (1 : ℝ)) x.2 * g x with hg'
    have hg'm : Measurable g' :=
      ((measurable_const.indicator hC).comp measurable_snd).mul hg
    have key : ∀ (M : Ω → Θ), Measurable M →
        ∫ ω in R.hist k ⁻¹' C, g (M ω, R.hist k ω) ∂μ
          = ∫ x, g' x ∂(μ.map fun ω => (M ω, R.hist k ω)) := by
      intro M hM
      rw [integral_map (hM.prodMk hH).aemeasurable hg'm.aestronglyMeasurable,
        ← integral_indicator (hH hC)]
      apply integral_congr_ae; apply ae_of_all; intro ω
      by_cases h : R.hist k ω ∈ C <;> simp [hg', Set.indicator, h]
    rw [key _ (R.measurable_Msamp k), key _ R.measurable_Mstar, hlaw]
  · exact stronglyMeasurable_condExp.aestronglyMeasurable
