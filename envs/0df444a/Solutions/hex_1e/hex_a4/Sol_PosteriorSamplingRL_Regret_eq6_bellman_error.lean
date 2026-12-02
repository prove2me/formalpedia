-- Prove2me | solution 1 for PosteriorSamplingRL.Regret.eq6_bellman_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:46:51.005569+00:00
-- url     : https://prove2.me/submissions/1f77aaf7-c04b-4d62-8626-7caa9816d176

import Mathlib
import Definitions.hex_1a.hex_4a.Def_PosteriorSamplingRL_Regret_Confidence
import Theorems.hex_a4.hex_ab.Thm_PosteriorSamplingRL_Regret_lemma2_dynamic_programming

open MeasureTheory ProbabilityTheory


namespace PosteriorSamplingRL.Regret.AuxLib

section basics


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma meanReward_mem (F : MDPFamily S A Θ) (θ : Θ) (s : Fin S) (a : Fin A) :
    0 ≤ meanReward F θ s a ∧ meanReward F θ s a ≤ 1 := by
  have := F.ν_markov s a
  have hae : ∀ᵐ r ∂(F.ν s a θ), r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact F.ν_support θ s a
  unfold meanReward
  constructor
  · exact integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  · calc ∫ r, r ∂(F.ν s a θ) ≤ ∫ _r, (1 : ℝ) ∂(F.ν s a θ) :=
          integral_mono_of_nonneg (hae.mono fun r hr => hr.1) (integrable_const _)
            (hae.mono fun r hr => hr.2)
      _ = 1 := by simp

lemma rewardAt_mem (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    0 ≤ rewardAt F θ π j s ∧ rewardAt F θ π j s ≤ 1 := by
  unfold rewardAt
  split_ifs
  · exact meanReward_mem F θ s _
  · exact ⟨le_refl _, zero_le_one⟩

lemma stepKernel_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    0 ≤ stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact ((F.P_kernel θ) s _).1 s'
  · exact zero_le_one
  · exact le_refl _

lemma stepKernel_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    ∑ s', stepKernel F θ π j s s' = 1 := by
  unfold stepKernel
  by_cases h : j < τ
  · simp only [h, dif_pos]; exact ((F.P_kernel θ) s _).2
  · simp only [h, dif_neg, not_false_eq_true]
    simp

lemma occ_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', 0 ≤ occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (stepKernel_nonneg F θ π _ x s')

lemma occ_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n, ∑ s', occ F θ π i s n s' = 1 := by
  intro n
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    simp only [occ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, stepKernel_sum, mul_one]
    exact ih

lemma value_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    0 ≤ value F θ π i s := by
  unfold value stepDist
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s' _ =>
    mul_nonneg (occ_nonneg F θ π i s _ s') (rewardAt_mem F θ π j s').1

lemma value_le (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    (i ≤ τ → value F θ π i s ≤ ((τ : ℝ) - i)) ∧ value F θ π i s ≤ τ := by
  have h1 : value F θ π i s ≤ ((Finset.Ico i τ).card : ℝ) := by
    unfold value stepDist
    calc ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * rewardAt F θ π j s'
        ≤ ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * 1 := by
          gcongr with j _ s' _
          · exact occ_nonneg F θ π i s _ s'
          · exact (rewardAt_mem F θ π j s').2
      _ = ((Finset.Ico i τ).card : ℝ) := by
          simp_rw [mul_one, occ_sum]; simp
  rw [Nat.card_Ico] at h1
  constructor
  · intro h
    rw [Nat.cast_sub h] at h1; exact h1
  · calc value F θ π i s ≤ (((τ - i : ℕ)) : ℝ) := h1
      _ ≤ τ := by exact_mod_cast Nat.sub_le τ i

lemma dist_sum_mul_le {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, g s ≤ c) : ∑ s, ρ s * g s ≤ c := by
  calc ∑ s, ρ s * g s ≤ ∑ s, ρ s * c := by
        gcongr with s; exact hρ.1 s; exact hg s
    _ = c := by rw [← Finset.sum_mul, hρ.2, one_mul]

lemma dist_le_sum_mul {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, c ≤ g s) : c ≤ ∑ s, ρ s * g s := by
  calc c = ∑ s, ρ s * c := by rw [← Finset.sum_mul, hρ.2, one_mul]
    _ ≤ ∑ s, ρ s * g s := by
        gcongr with s; exact hρ.1 s; exact hg s

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma Δ_nonneg (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (hτ : 1 ≤ τ)
    (hsel : ∀ θ, IsOptimal F θ (sel θ)) (k : ℕ) (ω : Ω) : 0 ≤ R.Δ k ω := by
  unfold PSRLRun.Δ
  apply dist_le_sum_mul hρ
  intro s
  have := hsel (R.Mstar ω) (sel (R.Msamp k ω)) 0 (by omega) s
  linarith

lemma Δ_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) : R.Δ k ω ≤ τ := by
  unfold PSRLRun.Δ
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Mstar ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    R.Δtilde k ω ≤ τ := by
  unfold PSRLRun.Δtilde
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_ge (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    -(τ : ℝ) ≤ R.Δtilde k ω := by
  unfold PSRLRun.Δtilde
  apply dist_le_sum_mul hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δ_eq_zero_of_A (R : PSRLRun F ρ f sel μ) (hA : A = 1) (k : ℕ) (ω : Ω) : R.Δ k ω = 0 := by
  subst hA
  unfold PSRLRun.Δ
  have : sel (R.Mstar ω) = sel (R.Msamp k ω) := by
    funext s j; exact Subsingleton.elim _ _
  rw [this]; simp


end basics

section meas


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma measurable_meanReward (F : MDPFamily S A Θ) (s : Fin S) (a : Fin A) :
    Measurable fun θ => meanReward F θ s a := by
  unfold meanReward
  exact (StronglyMeasurable.integral_kernel (κ := F.ν s a) stronglyMeasurable_id).measurable

lemma measurable_rewardAt (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    Measurable fun θ => rewardAt F θ π j s := by
  unfold rewardAt
  split_ifs
  · exact measurable_meanReward F s _
  · exact measurable_const

lemma measurable_stepKernel (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    Measurable fun θ => stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact F.P_measurable s _ s'
  · exact measurable_const
  · exact measurable_const

lemma measurable_occ (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', Measurable fun θ => occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; exact measurable_const
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.measurable_sum _ fun x _ => (ih x).mul (measurable_stepKernel F π _ x s')

lemma measurable_value (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    Measurable fun θ => value F θ π i s := by
  unfold value stepDist
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s' _ =>
    (measurable_occ F π i s _ s').mul (measurable_rewardAt F π j s')

/-- Joint measurability in the parameter and the policy. -/
lemma measurable_value_pair (F : MDPFamily S A Θ) (i : ℕ) (s : Fin S) :
    Measurable fun p : Θ × Policy S A τ => value F p.1 p.2 i s :=
  measurable_from_prod_countable_left fun π => measurable_value F π i s

lemma measurable_value_comp {Ω : Type} [MeasurableSpace Ω] (F : MDPFamily S A Θ)
    {sel : Θ → Policy S A τ} (hsel : Measurable sel) {M M' : Ω → Θ} (hM : Measurable M)
    (hM' : Measurable M') (i : ℕ) (s : Fin S) :
    Measurable fun ω => value F (M ω) (sel (M' ω)) i s := by
  have h1 : Measurable fun ω => (M ω, sel (M' ω)) := hM.prodMk (hsel.comp hM')
  have h2 := (measurable_value_pair F i s).comp h1
  exact h2

lemma measurable_sel_apply {Ω : Type} [MeasurableSpace Ω] {sel : Θ → Policy S A τ}
    (hsel : Measurable sel) {M : Ω → Θ} (hM : Measurable M) {s : Ω → Fin S} (hs : Measurable s)
    (j : Fin τ) : Measurable fun ω => sel (M ω) (s ω) j := by
  have h : Measurable fun p : Policy S A τ × Fin S => p.1 p.2 j :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_id)
  exact h.comp ((hsel.comp hM).prodMk hs)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_Δ (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δ k) := by
  unfold PSRLRun.Δ
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel R.measurable_Mstar R.measurable_Mstar 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))

lemma measurable_Δtilde (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δtilde k) := by
  unfold PSRLRun.Δtilde
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel (R.measurable_Msamp k) (R.measurable_Msamp k) 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))


end meas

section law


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


end law

end PosteriorSamplingRL.Regret.AuxLib

namespace PosteriorSamplingRL.Regret.AuxTele

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]
  {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- `G_k = σ(M*, M_0, …, M_{k-1}, H_{t_k}) ∨ σ(M_k)`. -/
abbrev Gk (R : PSRLRun F ρ f sel μ) (k : ℕ) : MeasurableSpace Ω :=
  beforeSigma sel R.Mstar R.Msamp R.st R.rw k ⊔ MeasurableSpace.comap (R.Msamp k) inferInstance

/-- `D_j(s) = V^{M_k}_{µ_k,j}(s) - V^{M*}_{µ_k,j}(s)`. -/
noncomputable def Dk (R : PSRLRun F ρ f sel μ) (k j : ℕ) (ω : Ω) (s : Fin S) : ℝ :=
  value F (R.Msamp k ω) (sel (R.Msamp k ω)) j s - value F (R.Mstar ω) (sel (R.Msamp k ω)) j s

/-- The Bellman error at an arbitrary state `s`. -/
noncomputable def Ek (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) : ℝ :=
  bellman F (R.Msamp k ω) (fun s => sel (R.Msamp k ω) s j)
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1)) s
    - bellman F (R.Mstar ω) (fun s => sel (R.Msamp k ω) s j)
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1)) s

lemma bellmanErr_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) :
    R.bellmanErr k j ω = Ek R k j ω (R.st k j.castSucc ω) := rfl

lemma Dk_step (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) :
    Dk R k j ω s = Ek R k j ω s
      + ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' * Dk R k ((j : ℕ) + 1) ω s' := by
  have h1 := (lemma2_dynamic_programming S A τ Θ F (R.Msamp k ω) (sel (R.Msamp k ω))).1 j j.isLt s
  have h2 := (lemma2_dynamic_programming S A τ Θ F (R.Mstar ω) (sel (R.Msamp k ω))).1 j j.isLt s
  simp only [Fin.eta] at h1 h2
  unfold Dk Ek
  rw [h1, h2]
  unfold bellman
  rw [show ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
      (value F (R.Msamp k ω) (sel (R.Msamp k ω)) (↑j + 1) s'
        - value F (R.Mstar ω) (sel (R.Msamp k ω)) (↑j + 1) s')
      = ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
          value F (R.Msamp k ω) (sel (R.Msamp k ω)) (↑j + 1) s'
        - ∑ s', F.P (R.Mstar ω) s (sel (R.Msamp k ω) s j) s' *
          value F (R.Mstar ω) (sel (R.Msamp k ω)) (↑j + 1) s' by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro s' _; ring]
  ring

lemma Dk_tau (R : PSRLRun F ρ f sel μ) (k : ℕ) (ω : Ω) (s : Fin S) : Dk R k τ ω s = 0 := by
  unfold Dk
  rw [(lemma2_dynamic_programming S A τ Θ F (R.Msamp k ω) (sel (R.Msamp k ω))).2,
    (lemma2_dynamic_programming S A τ Θ F (R.Mstar ω) (sel (R.Msamp k ω))).2]
  simp

lemma Dk_abs (R : PSRLRun F ρ f sel μ) (k j : ℕ) (ω : Ω) (s : Fin S) : |Dk R k j ω s| ≤ τ := by
  unfold Dk
  have := value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) j s
  have := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) j s
  have := (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) j s).2
  have := (value_le F (R.Mstar ω) (sel (R.Msamp k ω)) j s).2
  rw [abs_le]; constructor <;> linarith

lemma bellman_mem (θ : Θ) (d : Fin S → Fin A) (V : Fin S → ℝ) (c : ℝ) (hV0 : ∀ s, 0 ≤ V s)
    (hVc : ∀ s, V s ≤ c) (s : Fin S) : 0 ≤ bellman F θ d V s ∧ bellman F θ d V s ≤ 1 + c := by
  unfold bellman
  have hr := meanReward_mem F θ s (d s)
  have hk := F.P_kernel θ s (d s)
  have h1 : 0 ≤ ∑ s', F.P θ s (d s) s' * V s' :=
    Finset.sum_nonneg fun s' _ => mul_nonneg (hk.1 s') (hV0 s')
  have h2 : ∑ s', F.P θ s (d s) s' * V s' ≤ c := by
    calc ∑ s', F.P θ s (d s) s' * V s' ≤ ∑ s', F.P θ s (d s) s' * c := by
          gcongr with s' _; exact hk.1 s'; exact hVc s'
      _ = c := by rw [← Finset.sum_mul, hk.2, one_mul]
  constructor <;> linarith [hr.1, hr.2]

lemma Ek_abs (R : PSRLRun F ρ f sel μ) (k : ℕ) (j : Fin τ) (ω : Ω) (s : Fin S) :
    |Ek R k j ω s| ≤ τ + 1 := by
  unfold Ek
  have hV0 := fun s => value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s
  have hVc := fun s => (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s).2
  have h1 := bellman_mem (F := F) (R.Msamp k ω) (fun s => sel (R.Msamp k ω) s j) _ _ hV0 hVc s
  have h2 := bellman_mem (F := F) (R.Mstar ω) (fun s => sel (R.Msamp k ω) s j) _ _ hV0 hVc s
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

section measurability

variable (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)

lemma Mstar_Gk (k : ℕ) : Measurable[Gk R k] R.Mstar :=
  (comap_measurable R.Mstar).mono (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_rfl

lemma Msamp_Gk (k : ℕ) : Measurable[Gk R k] (R.Msamp k) :=
  (comap_measurable (R.Msamp k)).mono le_sup_right le_rfl

include hsel in
lemma Gk_le (k : ℕ) : Gk R k ≤ mΩ :=
  sup_le (before_le R hsel k) (R.measurable_Msamp k).comap_le

lemma Gk_le_pre (k : ℕ) (j : Fin τ) :
    Gk R k ≤ preSigma sel R.Mstar R.Msamp R.st R.rw k j
      ⊔ MeasurableSpace.comap (R.rw k j) inferInstance :=
  le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_rfl))

include hsel in
lemma pre_le (k : ℕ) (j : Fin τ) :
    preSigma sel R.Mstar R.Msamp R.st R.rw k j ⊔ MeasurableSpace.comap (R.rw k j) inferInstance
      ≤ mΩ := by
  refine sup_le (sup_le (sup_le (Gk_le R hsel k) ?_) ?_) (R.measurable_rw k j).comap_le
  · exact iSup₂_le fun i _ => (R.measurable_st k i).comap_le
  · exact iSup₂_le fun i _ => (R.measurable_rw k i).comap_le

lemma measurable_value_pair2 (F : MDPFamily S A Θ) (hsel : Measurable sel) (i : ℕ) (s : Fin S) :
    Measurable fun p : Θ × Θ => value F p.1 (sel p.2) i s := by
  have h1 : Measurable fun p : Θ × Θ => (p.1, sel p.2) := measurable_fst.prodMk (hsel.comp measurable_snd)
  have h2 := (measurable_value_pair F i s).comp h1
  exact h2

include hsel in
lemma Dk_meas_G (k j : ℕ) (s : Fin S) : Measurable[Gk R k] fun ω => Dk R k j ω s := by
  have hp1 : Measurable[Gk R k] fun ω => (R.Msamp k ω, R.Msamp k ω) :=
    (Msamp_Gk R k).prodMk (Msamp_Gk R k)
  have hp2 : Measurable[Gk R k] fun ω => (R.Mstar ω, R.Msamp k ω) :=
    (Mstar_Gk R k).prodMk (Msamp_Gk R k)
  have h1 := (measurable_value_pair2 F hsel j s).comp hp1
  have h2 := (measurable_value_pair2 F hsel j s).comp hp2
  have h3 := h1.sub h2
  exact h3

include hsel in
lemma Dk_meas (k j : ℕ) (s : Fin S) : Measurable fun ω => Dk R k j ω s :=
  (Dk_meas_G R hsel k j s).mono (Gk_le R hsel k) le_rfl

include hsel in
lemma Ek_meas (k : ℕ) (j : Fin τ) (s : Fin S) : Measurable fun ω => Ek R k j ω s := by
  unfold Ek bellman
  have hMk := R.measurable_Msamp k
  have hMs := R.measurable_Mstar
  have ha : Measurable fun ω => sel (R.Msamp k ω) s j :=
    measurable_sel_apply hsel hMk measurable_const j
  have hr : ∀ (M : Ω → Θ), Measurable M → Measurable fun ω => meanReward F (M ω) s (sel (R.Msamp k ω) s j) := by
    intro M hM
    have h : Measurable fun p : Θ × Fin A => meanReward F p.1 s p.2 :=
      measurable_from_prod_countable_left fun a => measurable_meanReward F s a
    exact h.comp (hM.prodMk ha)
  have hP : ∀ (M : Ω → Θ), Measurable M → ∀ s', Measurable fun ω => F.P (M ω) s (sel (R.Msamp k ω) s j) s' := by
    intro M hM s'
    have h : Measurable fun p : Θ × Fin A => F.P p.1 s p.2 s' :=
      measurable_from_prod_countable_left fun a => F.P_measurable s a s'
    exact h.comp (hM.prodMk ha)
  have hV : ∀ s', Measurable fun ω => value F (R.Msamp k ω) (sel (R.Msamp k ω)) ((j : ℕ) + 1) s' :=
    fun s' => measurable_value_comp F hsel hMk hMk _ s'
  exact ((hr _ hMk).add (Finset.measurable_sum _ fun s' _ => (hP _ hMk s').mul (hV s'))).sub
    ((hr _ hMs).add (Finset.measurable_sum _ fun s' _ => (hP _ hMs s').mul (hV s')))

include hsel in
lemma bellmanErr_meas (k : ℕ) (j : Fin τ) : Measurable (R.bellmanErr k j) := by
  have h : Measurable fun p : Ω × Fin S => Ek R k j p.1 p.2 :=
    measurable_from_prod_countable_left fun s => Ek_meas R hsel k j s
  have h2 := h.comp (measurable_id.prodMk (R.measurable_st k j.castSucc))
  exact h2

end measurability

/-- Transfer along a conditional law: `∫ Z 1_E = ∫ Z p` if `E[1_E | m] = p` and `Z` is a bounded
`m`-measurable function. -/
lemma transfer [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[mΩ] E) {p : Ω → ℝ}
    (hcond : μ[E.indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ] p) {Z : Ω → ℝ}
    (hZ : Measurable[m] Z) (c : ℝ) (hZb : ∀ ω, |Z ω| ≤ c) :
    ∫ ω, Z ω * E.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω, Z ω * p ω ∂μ := by
  rw [integral_mul_condExp hm hZ.stronglyMeasurable c (fun ω => by rw [Real.norm_eq_abs]; exact hZb ω)
    ((integrable_const (1 : ℝ)).indicator hE)]
  apply integral_congr_ae
  filter_upwards [hcond] with ω hω
  rw [hω]

lemma bdd_integrable [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) (c : ℝ)
    (hb : ∀ ω, |g ω| ≤ c) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable c (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω)

/-- One step of the telescoping: `E[Y D_j(s_j)] = E[Y e_j(s_j)] + E[Y D_{j+1}(s_{j+1})]`. -/
lemma tele_step [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (k : ℕ) {Y : Ω → ℝ} (hY : Measurable[Gk R k] Y) (hYb : ∀ ω, |Y ω| ≤ 1) (j : Fin τ) :
    ∫ ω, Y ω * Dk R k j ω (R.st k j.castSucc ω) ∂μ
      = ∫ ω, Y ω * R.bellmanErr k j ω ∂μ
        + ∫ ω, Y ω * Dk R k ((j : ℕ) + 1) ω (R.st k j.succ ω) ∂μ := by
  have hYm : Measurable Y := hY.mono (Gk_le R hsel k) le_rfl
  have hG' := Gk_le_pre R k j
  have hpre := pre_le R hsel k j
  -- transition step
  have htrans : ∀ s', ∫ ω, (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω ∂μ
      = ∫ ω, (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' ∂μ := by
    intro s'
    apply transfer hpre (R.measurable_st k j.succ (measurableSet_singleton s')) (R.transition k j s')
      (c := τ)
    · exact (hY.mul (Dk_meas_G R hsel k _ s')).mono hG' le_rfl
    · intro ω
      rw [abs_mul]
      calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| ≤ 1 * τ :=
            mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one
        _ = τ := one_mul _
  have hPmeas : ∀ s', Measurable fun ω =>
      F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' := by
    intro s'
    have ha : Measurable fun ω => sel (R.Msamp k ω) (R.st k j.castSucc ω) j :=
      measurable_sel_apply hsel (R.measurable_Msamp k) (R.measurable_st k j.castSucc) j
    have h : Measurable fun p : Θ × (Fin S × Fin A) => F.P p.1 p.2.1 p.2.2 s' :=
      measurable_from_prod_countable_left fun sa => F.P_measurable sa.1 sa.2 s'
    exact h.comp (R.measurable_Mstar.prodMk ((R.measurable_st k j.castSucc).prodMk ha))
  have hPb : ∀ s' ω, |F.P (R.Mstar ω) (R.st k j.castSucc ω)
      (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s'| ≤ 1 := by
    intro s' ω
    have hk := F.P_kernel (R.Mstar ω) (R.st k j.castSucc ω)
      (sel (R.Msamp k ω) (R.st k j.castSucc ω) j)
    rw [abs_le]; constructor
    · linarith [hk.1 s']
    · rw [← hk.2]
      exact Finset.single_le_sum (fun i _ => hk.1 i) (Finset.mem_univ s')
  -- pointwise identities
  have hpt1 : ∀ ω, Y ω * Dk R k j ω (R.st k j.castSucc ω)
      = Y ω * R.bellmanErr k j ω + ∑ s', (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s' := by
    intro ω
    rw [Dk_step R k j ω (R.st k j.castSucc ω), bellmanErr_eq, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro s' _; ring
  have hpt2 : ∀ ω, Y ω * Dk R k ((j : ℕ) + 1) ω (R.st k j.succ ω)
      = ∑ s', (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
        {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [Set.indicator, Set.mem_setOf_eq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  have hint1 : ∀ s', Integrable (fun ω => (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
      F.P (R.Mstar ω) (R.st k j.castSucc ω) (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s') μ := by
    intro s'
    apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s')).mul (hPmeas s')) (τ : ℝ)
    intro ω
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_mul]
    calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| * |F.P (R.Mstar ω) (R.st k j.castSucc ω)
          (sel (R.Msamp k ω) (R.st k j.castSucc ω) j) s'| ≤ 1 * τ * 1 := by
          apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one)
            (hPb s' ω) (abs_nonneg _) (by positivity)
      _ = τ := by ring
  have hint2 : ∀ s', Integrable (fun ω => (Y ω * Dk R k ((j : ℕ) + 1) ω s') *
      {ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω) μ := by
    intro s'
    apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s')).mul
      (measurable_const.indicator (R.measurable_st k j.succ (measurableSet_singleton s')))) (τ : ℝ)
    intro ω
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_mul]
    have hi : |{ω | R.st k j.succ ω = s'}.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
      simp only [Set.indicator]; split_ifs <;> simp
    calc |Y ω| * |Dk R k ((j : ℕ) + 1) ω s'| * |{ω | R.st k j.succ ω = s'}.indicator
          (fun _ => (1 : ℝ)) ω| ≤ 1 * τ * 1 := by
          apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s') (abs_nonneg _) zero_le_one)
            hi (abs_nonneg _) (by positivity)
      _ = τ := by ring
  have hintE : Integrable (fun ω => Y ω * R.bellmanErr k j ω) μ := by
    apply bdd_integrable (hYm.mul (bellmanErr_meas R hsel k j)) ((τ : ℝ) + 1)
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul, bellmanErr_eq]
    calc |Y ω| * |Ek R k j ω (R.st k j.castSucc ω)| ≤ 1 * (τ + 1) :=
          mul_le_mul (hYb ω) (Ek_abs R k j ω _) (abs_nonneg _) zero_le_one
      _ = τ + 1 := one_mul _
  simp_rw [hpt1, hpt2]
  rw [integral_add hintE (integrable_finset_sum _ fun s' _ => hint1 s'),
    integral_finset_sum _ fun s' _ => hint1 s', integral_finset_sum _ fun s' _ => hint2 s']
  congr 1
  apply Finset.sum_congr rfl; intro s' _
  exact (htrans s').symm


lemma Δtilde_eq (R : PSRLRun F ρ f sel μ) (k : ℕ) (ω : Ω) :
    R.Δtilde k ω = ∑ s, ρ s * Dk R k 0 ω s := rfl

/-- The telescoping identity, unconditional form of (6): for bounded `G_k`-measurable `Y`,
`E[Y Δ̃_k] = E[Y ∑_j e_j(s_{k,j})]`. -/
lemma tele [IsProbabilityMeasure μ] (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel)
    (k : ℕ) {Y : Ω → ℝ} (hY : Measurable[Gk R k] Y) (hYb : ∀ ω, |Y ω| ≤ 1) :
    ∫ ω, Y ω * R.Δtilde k ω ∂μ = ∫ ω, Y ω * ∑ j : Fin τ, R.bellmanErr k j ω ∂μ := by
  have hYm : Measurable Y := hY.mono (Gk_le R hsel k) le_rfl
  have hGle := Gk_le R hsel k
  -- reset step
  have hreset : ∫ ω, Y ω * R.Δtilde k ω ∂μ = ∫ ω, Y ω * Dk R k 0 ω (R.st k 0 ω) ∂μ := by
    have hint1 : ∀ s, Integrable (fun ω => (Y ω * Dk R k 0 ω s) *
        {ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω) μ := by
      intro s
      apply bdd_integrable ((hYm.mul (Dk_meas R hsel k _ s)).mul
        (measurable_const.indicator (R.measurable_st k 0 (measurableSet_singleton s)))) (τ : ℝ)
      intro ω
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul]
      have hi : |{ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
        simp only [Set.indicator]; split_ifs <;> simp
      calc |Y ω| * |Dk R k 0 ω s| * |{ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω|
          ≤ 1 * τ * 1 := by
            apply mul_le_mul (mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one)
              hi (abs_nonneg _) (by positivity)
        _ = τ := by ring
    have hint2 : ∀ s, Integrable (fun ω => (Y ω * Dk R k 0 ω s) * ρ s) μ := by
      intro s
      exact ((bdd_integrable (hYm.mul (Dk_meas R hsel k _ s)) (τ : ℝ) (fun ω => by
        simp only [Pi.mul_apply]; rw [abs_mul]
        calc |Y ω| * |Dk R k 0 ω s| ≤ 1 * τ :=
              mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one
          _ = τ := one_mul _)).mul_const (ρ s))
    have hpt1 : ∀ ω, Y ω * R.Δtilde k ω = ∑ s, (Y ω * Dk R k 0 ω s) * ρ s := by
      intro ω; rw [Δtilde_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    have hpt2 : ∀ ω, Y ω * Dk R k 0 ω (R.st k 0 ω)
        = ∑ s, (Y ω * Dk R k 0 ω s) * {ω | R.st k 0 ω = s}.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      simp only [Set.indicator, Set.mem_setOf_eq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]; simp
    simp_rw [hpt1, hpt2]
    rw [integral_finset_sum _ fun s _ => hint1 s, integral_finset_sum _ fun s _ => hint2 s]
    apply Finset.sum_congr rfl; intro s _
    symm
    exact transfer hGle (R.measurable_st k 0 (measurableSet_singleton s)) (R.reset k s)
      (hY.mul (Dk_meas_G R hsel k 0 s)) (τ : ℝ) (fun ω => by
        rw [abs_mul]
        calc |Y ω| * |Dk R k 0 ω s| ≤ 1 * τ :=
              mul_le_mul (hYb ω) (Dk_abs R k _ ω s) (abs_nonneg _) zero_le_one
          _ = τ := one_mul _)
  -- telescoping
  set g : ℕ → ℝ := fun i => if h : i ≤ τ then
      ∫ ω, Y ω * Dk R k i ω (R.st k ⟨i, Nat.lt_succ_of_le h⟩ ω) ∂μ else 0 with hg
  have hstep : ∀ j : Fin τ, ∫ ω, Y ω * R.bellmanErr k j ω ∂μ = g j - g (j + 1) := by
    intro j
    have h1 : (j : ℕ) ≤ τ := j.isLt.le
    have h2 : (j : ℕ) + 1 ≤ τ := j.isLt
    simp only [hg, dif_pos h1, dif_pos h2]
    have e1 : (⟨(j : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (τ + 1)) = j.castSucc := rfl
    have e2 : (⟨(j : ℕ) + 1, Nat.lt_succ_of_le h2⟩ : Fin (τ + 1)) = j.succ := rfl
    rw [e1, e2, tele_step R hsel k hY hYb j]
    ring
  have hgτ : g τ = 0 := by
    simp only [hg, dif_pos le_rfl, Dk_tau, mul_zero, integral_zero]
  have hint3 : ∀ j : Fin τ, Integrable (fun ω => Y ω * R.bellmanErr k j ω) μ := by
    intro j
    apply bdd_integrable (hYm.mul (bellmanErr_meas R hsel k j)) ((τ : ℝ) + 1)
    intro ω; simp only [Pi.mul_apply]; rw [abs_mul, bellmanErr_eq]
    calc |Y ω| * |Ek R k j ω (R.st k j.castSucc ω)| ≤ 1 * (τ + 1) :=
          mul_le_mul (hYb ω) (Ek_abs R k j ω _) (abs_nonneg _) zero_le_one
      _ = τ + 1 := one_mul _
  rw [hreset]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun j _ => hint3 j]
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i + 1)) τ, Finset.sum_range_sub', hgτ, sub_zero]
  simp only [hg, dif_pos (Nat.zero_le τ)]
  rfl

end PosteriorSamplingRL.Regret.AuxTele

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib PosteriorSamplingRL.Regret.AuxTele

theorem solution (S A τ : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hτ : 1 ≤ τ)
    (Θ : Type) [MeasurableSpace Θ] (F : MDPFamily S A Θ) (ρ : Fin S → ℝ) (hρ : IsDist ρ)
    (f : Measure Θ) (sel : Θ → Policy S A τ) (hsel : ∀ θ, IsOptimal F θ (sel θ))
    (hsel_meas : Measurable sel)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : PSRLRun F ρ f sel μ) (k : ℕ) :
    μ[R.Δtilde k | R.pairSigma k]
      =ᵐ[μ] μ[fun ω => ∑ j : Fin τ, R.bellmanErr k j ω | R.pairSigma k] := by
  have hpG : R.pairSigma k ≤ Gk R k :=
    sup_le ((comap_measurable R.Mstar).mono le_rfl le_rfl |>.comap_le.trans
      (le_sup_of_le_left (le_sup_of_le_left le_sup_left))) le_sup_right
  have hGle := Gk_le R hsel_meas k
  have hp : R.pairSigma k ≤ ‹MeasurableSpace Ω› := hpG.trans hGle
  have hint1 : Integrable (R.Δtilde k) μ := by
    apply bdd_integrable (measurable_Δtilde R hsel_meas k) (τ : ℝ)
    intro ω; rw [abs_le]; exact ⟨Δtilde_ge R hρ k ω, Δtilde_le R hρ k ω⟩
  have hint2 : Integrable (fun ω => ∑ j : Fin τ, R.bellmanErr k j ω) μ := by
    apply integrable_finset_sum _ fun j _ => ?_
    apply bdd_integrable (bellmanErr_meas R hsel_meas k j) ((τ : ℝ) + 1)
    intro ω; rw [bellmanErr_eq]; exact Ek_abs R k j ω _
  apply ae_eq_condExp_of_forall_setIntegral_eq hp hint2
  · intro s _ _; exact integrable_condExp.integrableOn
  · intro s hs _
    rw [setIntegral_condExp hp hint1 hs]
    have hsG : MeasurableSet[Gk R k] s := hpG s hs
    have hY : Measurable[Gk R k] (s.indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator hsG
    have hYb : ∀ ω, |s.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
      intro ω; simp only [Set.indicator]; split_ifs <;> simp
    have key := tele R hsel_meas k hY hYb
    have hs' : MeasurableSet s := hp s hs
    rw [← integral_indicator hs', ← integral_indicator hs']
    have e1 : ∀ (g : Ω → ℝ), ∫ ω, s.indicator g ω ∂μ
        = ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * g ω ∂μ := by
      intro g; congr 1; funext ω; by_cases h : ω ∈ s <;> simp [h]
    rw [e1 (R.Δtilde k), e1 (fun ω => ∑ j : Fin τ, R.bellmanErr k j ω)]
    exact key
  · exact stronglyMeasurable_condExp.aestronglyMeasurable
