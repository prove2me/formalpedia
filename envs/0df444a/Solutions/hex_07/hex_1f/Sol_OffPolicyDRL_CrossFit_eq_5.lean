-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T23:32:45.827381+00:00
-- url     : https://prove2.me/submissions/88eeb15a-61e1-42fa-9170-09a10d429295

import Definitions.hex_31.hex_d0.Def_OffPolicyDRL_CrossFit_Model

set_option autoImplicit false

section OccupancyPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

-- Bounded integrals and Markov powers reused from the accepted variance packet.
theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def stateAction (t : ℕ) : Measure (S × A) := M.margSA M.ν0e M.πe t
noncomputable def stateOnly (t : ℕ) : Measure S := M.margS M.ν0e M.πe t

include hM in
theorem stateAction_prob (t : ℕ) : IsProbabilityMeasure (stateAction M t) := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  letI := step_markov M hM t
  unfold stateAction MDP.margSA
  infer_instance

include hM in
theorem stateOnly_prob (t : ℕ) : IsProbabilityMeasure (stateOnly M t) := by
  letI := stateAction_prob M hM t
  change IsProbabilityMeasure ((stateAction M t).map Prod.fst)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem stateAction_zero : stateAction M 0 = M.ν0e ⊗ₘ M.πe := by
  simp [stateAction, MDP.margSA, MDP.stepKernelPow, Measure.id_comp]

include hM in
theorem stateAction_succ (t : ℕ) :
    stateAction M (t+1) = (M.P ∘ₘ stateAction M t) ⊗ₘ M.πe := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  calc
    _ = (Kernel.id ×ₖ M.πe) ∘ₘ (M.P ∘ₘ stateAction M t) := by
      rw [Measure.comp_assoc]
      unfold stateAction MDP.margSA
      rw [MDP.stepKernelPow, MDP.stepKernel, Measure.comp_assoc]
    _ = _ := (Measure.compProd_eq_comp_prod _ _).symm

include hM in
theorem stateOnly_zero : stateOnly M 0 = M.ν0e := by
  letI := hM.prob_ν0e
  letI := hM.markov_πe
  change (stateAction M 0).fst = M.ν0e
  rw [stateAction_zero, Measure.fst_compProd]

include hM in
theorem stateOnly_succ (t : ℕ) : stateOnly M (t+1) = M.P ∘ₘ stateAction M t := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  change (stateAction M (t+1)).fst = _
  rw [stateAction_succ M hM, Measure.fst_compProd]

include hM in
theorem stateAction_disintegrate (t : ℕ) : stateAction M t = stateOnly M t ⊗ₘ M.πe := by
  cases t with
  | zero => rw [stateOnly_zero M hM, stateAction_zero]
  | succ t => rw [stateOnly_succ M hM, stateAction_succ M hM]

noncomputable def weights (t : ℕ) : ENNReal := ENNReal.ofReal (M.γ ^ t)
noncomputable def scale : ENNReal := ENNReal.ofReal (1-M.γ)
noncomputable def stateSeries : Measure S := Measure.sum fun t => weights M t • stateOnly M t

include hM in
theorem weights_succ (t : ℕ) : weights M (t+1) = weights M t * ENNReal.ofReal M.γ := by
  unfold weights
  rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hM.γ_nonneg _)]

include hM in
theorem stateSeries_mass : stateSeries M Set.univ = (scale M)⁻¹ := by
  have hprob (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  simp only [stateSeries, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    hprob, mul_one, weights, ENNReal.ofReal_pow hM.γ_nonneg]
  rw [ENNReal.tsum_geometric, scale, ENNReal.ofReal_sub _ hM.γ_nonneg, ENNReal.ofReal_one]

include hM in
theorem stateSeries_finite : IsFiniteMeasure (stateSeries M) := by
  constructor
  rw [stateSeries_mass M hM]
  exact lt_of_le_of_ne le_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)))

theorem occ_eq : M.occ = scale M • stateSeries M := rfl

include hM in
theorem occ_prob : IsProbabilityMeasure M.occ := by
  constructor
  rw [occ_eq, Measure.smul_apply, smul_eq_mul, stateSeries_mass M hM]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)) ENNReal.ofReal_ne_top

include hM in
theorem occ_state_action : M.occ ⊗ₘ M.πe =
    scale M • Measure.sum (fun t => weights M t • stateAction M t) := by
  letI := hM.markov_πe
  letI := stateSeries_finite M hM
  letI (t : ℕ) := stateOnly_prob M hM t
  haveI (t : ℕ) : SFinite (weights M t • stateOnly M t) := by
    letI : IsFiniteMeasure (weights M t • stateOnly M t) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    infer_instance
  rw [occ_eq, Measure.compProd_smul_left, stateSeries, Measure.compProd_sum_left]
  congr 1
  apply congrArg Measure.sum
  funext t
  rw [Measure.compProd_smul_left, ← stateAction_disintegrate M hM]

include hM in
theorem occ_balance : M.occ = scale M • M.ν0e +
    ENNReal.ofReal M.γ • (M.P ∘ₘ (M.occ ⊗ₘ M.πe)) := by
  rw [occ_state_action M hM, Measure.comp_smul, Measure.bind_sum _ _ M.P.aemeasurable, occ_eq]
  simp_rw [Measure.comp_smul, ← stateOnly_succ M hM]
  ext s hs
  simp only [stateSeries, Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.sum_apply _ hs]
  have htail : (∑' t, weights M (t+1) * stateOnly M (t+1) s) =
      ENNReal.ofReal M.γ * ∑' t, weights M t * stateOnly M (t+1) s := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro t
    rw [weights_succ M hM]
    ac_rfl
  rw [tsum_eq_zero_add' ENNReal.summable, stateOnly_zero M hM, htail,
    show weights M 0 = 1 by simp [weights], one_mul, mul_add]
  ac_rfl

end OffPolicyDRL.CrossFit.Occupancy
end OccupancyPacket

section ObservationChangePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

/-- Change the first marginal of a composition product, leaving the kernel fixed. -/
theorem density_compProd_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsFiniteKernel κ] (d : X → ℝ≥0∞) (hd : Measurable d)
    (heq : ν.withDensity d = μ) : (ν ⊗ₘ κ).withDensity (fun x => d x.1) = μ ⊗ₘ κ := by
  have hac : μ ≪ ν := heq ▸ withDensity_absolutelyContinuous ν d
  have hr : μ.rnDeriv ν =ᵐ[ν] d := heq ▸ Measure.rnDeriv_withDensity ν hd
  have hrprod := Measure.ae_eq_compProd_of_ae_eq_fst κ (by fun_prop) hd hr
  have h := (rnDeriv_measure_compProd_left μ ν κ).trans hrprod
  rw [withDensity_congr_ae h.symm]
  exact Measure.withDensity_rnDeriv_eq _ _ (hac.compProd_left _)

/-- A finite change of measure gives both weighted integrability and the
integral identity, even if the density itself is unbounded. -/
theorem integral_of_density {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν] {d : X → ℝ≥0∞} (hd : Measurable d)
    (hν : μ.withDensity d = ν) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => (d x).toReal * f x) μ ∧
      (∫ x, (d x).toReal * f x ∂μ) = ∫ x, f x ∂ν := by
  have hderiv : ν.rnDeriv μ =ᵐ[μ] d := hν ▸ Measure.rnDeriv_withDensity μ hd
  have hdtop : ∀ᵐ x ∂μ, d x < ∞ := by
    filter_upwards [hderiv, Measure.rnDeriv_lt_top ν μ] with x hx ht
    exact hx ▸ ht
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hd hdtop).mp (hν.symm ▸ hf)
  · rw [← hν, integral_withDensity_eq_integral_toReal_smul hd hdtop]
    simp only [smul_eq_mul]

-- The exact recorded observation marginals from the accepted variance packet.
theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

abbrev Observation (S A : Type*) := S × A × ℝ × S
abbrev RawObservation (S A : Type*) := (S × A) × (ℝ × S)

def regroup (x : RawObservation S A) : Observation S A := (x.1.1, x.1.2, x.2.1, x.2.2)

noncomputable def rawBehavior : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def rawEvaluation : Measure (RawObservation S A) :=
  (M.occ ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def actionDensity [MeasurableSpace.CountablyGenerated A] (x : S × A) : ℝ≥0∞ :=
  M.occ.rnDeriv M.ν0b x.1 * Kernel.rnDeriv M.πe M.πb x.1 x.2

variable [MeasurableSpace.CountablyGenerated A]

theorem actionDensity_measurable : Measurable (actionDensity M) :=
  ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul (Kernel.measurable_rnDeriv _ _)

include hM in
theorem weighted_state_action : (M.ν0b ⊗ₘ M.πb).withDensity (actionDensity M) = M.occ ⊗ₘ M.πe := by
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.prob_ν0b
  letI := occ_prob M hM
  let d := Kernel.rnDeriv M.πe M.πb
  have hK : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  haveI : IsMarkovKernel (M.πb.withDensity d) := hK ▸ hM.markov_πe
  have hObs : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => M.occ.rnDeriv M.ν0b x.1) = M.occ ⊗ₘ M.πb :=
    density_compProd_fst M.occ M.ν0b M.πb _ (Measure.measurable_rnDeriv _ _)
      (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac)
  unfold actionDensity
  rw [show (fun x : S × A => M.occ.rnDeriv M.ν0b x.1 * d x.1 x.2) =
      ((fun x => M.occ.rnDeriv M.ν0b x.1) * fun x => d x.1 x.2) by rfl,
    withDensity_mul _ (by fun_prop) (Kernel.measurable_rnDeriv _ _), hObs,
    ← Measure.compProd_withDensity (Kernel.measurable_rnDeriv _ _), hK]

include hM in
theorem raw_eval_prob : IsProbabilityMeasure (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  infer_instance

include hM in
theorem raw_density : (rawBehavior M).withDensity (fun x => actionDensity M x.1) = rawEvaluation M := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πe
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawBehavior rawEvaluation
  exact density_compProd_fst _ _ _ _ (actionDensity_measurable M) (weighted_state_action M hM)

include hM in
theorem integral_weighted_observation {G : Observation S A → ℝ} (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawEvaluation M)) :
    Integrable (fun o => M.w o.1 * M.η o.1 o.2.1 * G o) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * G o ∂M.obsLaw) = ∫ x, G (regroup x) ∂rawEvaluation M := by
  letI := raw_eval_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  let W : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * G o
  have hD : Measurable (fun x : RawObservation S A => actionDensity M x.1) :=
    (actionDensity_measurable M).comp measurable_fst
  have hm : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have hW : Measurable W := by
    have hw : Measurable M.w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have he : Measurable (fun x : S × A => M.η x.1 x.2) :=
      (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal
    have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
    exact ((hw.comp measurable_fst).mul (he.comp hsa)).mul hG
  have hcomp : W ∘ regroup = fun x => (actionDensity M x.1).toReal * G (regroup x) := by
    funext x
    simp only [W, Function.comp_apply, regroup, actionDensity, ENNReal.toReal_mul, Model.w, Model.η]
  have h := integral_of_density (rawBehavior M) (rawEvaluation M) hD (raw_density M hM) hInt
  change Integrable W ((rawBehavior M).map regroup) ∧
    (∫ o, W o ∂((rawBehavior M).map regroup)) = _
  refine ⟨(integrable_map_measure hW.aestronglyMeasurable hm.aemeasurable).2 ?_, ?_⟩
  · rw [hcomp]; exact h.1
  · rw [integral_map hm.aemeasurable hW.aestronglyMeasurable]
    change (∫ x, (W ∘ regroup) x ∂rawBehavior M) = _
    rw [hcomp]
    exact h.2

include hM in
theorem integral_weighted_state {f : S → ℝ} (hf : Measurable f) (hInt : Integrable f M.occ) :
    Integrable (fun o : Observation S A => M.w o.1 * f o.1) M.obsLaw ∧
    (∫ o, M.w o.1 * f o.1 ∂M.obsLaw) = ∫ s, f s ∂M.occ := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  let F := fun s => M.w s * f s
  have hF : Measurable F := ((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hf
  have h := integral_of_density M.ν0b M.occ (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac) hInt
  change Integrable (F ∘ Prod.fst) M.obsLaw ∧ (∫ o, (F ∘ Prod.fst) o ∂M.obsLaw) = _
  constructor
  · apply (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).1
    rw [obs_state M hM]
    exact h.1
  · have hm : Measurable (Prod.fst : Observation S A → S) := measurable_fst
    calc
      _ = ∫ s, F s ∂(M.obsLaw.map Prod.fst) := (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [obs_state M hM]; exact h.2

include hM in
theorem rawEvaluation_next : (rawEvaluation M).map (fun x => x.2.2) = M.P ∘ₘ (M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  rw [show (rawEvaluation M).map (fun x => x.2.2) = (rawEvaluation M).snd.map Prod.snd by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_snd]; rfl]
  rw [rawEvaluation, Measure.snd_compProd, Measure.map_comp _ _ measurable_snd]
  rw [← Kernel.snd_eq, Kernel.snd_prod]

end OffPolicyDRL.CrossFit.Occupancy
end ObservationChangePacket

section RewardIdentityPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def actionSeries : Measure (S × A) := Measure.sum fun t => weights M t • stateAction M t

include hM in
theorem actionSeries_finite : IsFiniteMeasure (actionSeries M) := by
  have ha (t : ℕ) : stateAction M t Set.univ = 1 := (stateAction_prob M hM t).measure_univ
  have hb (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  have he : actionSeries M Set.univ = stateSeries M Set.univ := by
    simp only [actionSeries, stateSeries, Measure.sum_apply _ MeasurableSet.univ,
      Measure.smul_apply, smul_eq_mul, ha, hb]
  constructor
  rw [he]
  exact (stateSeries_finite M hM).measure_univ_lt_top

noncomputable def discountedTerms (t : ℕ) : ℝ :=
  M.γ ^ t * ∫ x, M.meanReward x ∂stateAction M t

include hM in
theorem discountedTerms_summable : Summable (discountedTerms M) := by
  have hbound (t : ℕ) : ‖discountedTerms M t‖ ≤ M.γ ^ t * M.Rmax := by
    letI := stateAction_prob M hM t
    unfold discountedTerms
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm

include hM in
theorem value_series : M.ρ = (1-M.γ) * ∑' t, discountedTerms M t := by
  have hγ := (hasSum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hh := (discountedTerms_summable M hM).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have H := (hγ.inv₀ (inv_ne_zero (sub_ne_zero.mpr hM.γ_lt_one.ne'))).mul hh
  have H' : Tendsto (fun T : ℕ => M.policyValueT M.γ M.ν0e M.πe T) atTop
      (𝓝 ((1 - M.γ) * ∑' t, discountedTerms M t)) := by
    simpa only [Function.comp_apply, inv_inv, MDP.policyValueT, discountedTerms, stateAction] using H
  exact H'.limUnder_eq

private theorem bounded_integrable_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

include hM in
theorem value_occ_integral : M.ρ = ∫ x, M.meanReward x ∂(M.occ ⊗ₘ M.πe) := by
  letI := actionSeries_finite M hM
  have hi : Integrable M.toMDP.meanReward (actionSeries M) :=
    bounded_integrable_finite (mean_measurable M hM) (mean_norm_le M hM)
  rw [value_series M hM, occ_state_action M hM]
  rw [integral_smul_measure, integral_sum_measure hi]
  simp only [scale, ENNReal.toReal_ofReal (sub_nonneg.mpr hM.γ_lt_one.le), smul_eq_mul]
  congr 1
  apply tsum_congr
  intro t
  rw [integral_smul_measure, weights, ENNReal.toReal_ofReal (pow_nonneg hM.γ_nonneg _)]
  rfl

include hM in
theorem raw_reward_integrable : Integrable (fun x : RawObservation S A => x.2.1) (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI := raw_eval_prob M hM
  have hs : ∀ᵐ x : RawObservation S A ∂rawEvaluation M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawEvaluation
    apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
    refine Eventually.of_forall fun x => ?_
    change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
    change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
    rw [Kernel.fst_prod]
    exact hM.bounded.reward_mem x
  have hm : Measurable (fun x : RawObservation S A => x.2.1) := by fun_prop
  apply (integrable_const M.Rmax).mono' hm.aestronglyMeasurable
  filter_upwards [hs] with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

include hM in
theorem raw_reward_eval : (∫ x : RawObservation S A, x.2.1 ∂rawEvaluation M) =
    ∫ y, M.meanReward y ∂(M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  rw [Measure.integral_compProd (raw_reward_integrable M hM)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ o : ℝ × S, o.1 ∂(M.Rw ×ₖ M.P) x) = ∫ r, r ∂M.Rw x
  have hmap : ((M.Rw ×ₖ M.P) x).map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  rw [← hmap]
  exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm

include hM in
theorem weighted_reward :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * o.2.2.1) M.obsLaw ∧
    M.ρ = ∫ o, M.w o.1 * M.η o.1 o.2.1 * o.2.2.1 ∂M.obsLaw := by
  let G : Observation S A → ℝ := fun o => o.2.2.1
  have hG : Measurable G := by unfold G; fun_prop
  have hi : Integrable (G ∘ regroup) (rawEvaluation M) := raw_reward_integrable M hM
  obtain ⟨hI,hEq⟩ := integral_weighted_observation M hM hG hi
  exact ⟨hI, (value_occ_integral M hM).trans ((raw_reward_eval M hM).symm.trans hEq.symm)⟩

end OffPolicyDRL.CrossFit.Occupancy
end RewardIdentityPacket

section BellmanPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnTerm (t : ℕ) (x : S × A) : ℝ :=
  M.γ ^ t * ∫ y, M.meanReward y ∂(M.stepKernelPow M.πe t x)

include hM in
theorem returnTerm_meas (k : ℕ) : Measurable (returnTerm M k) := by
  letI := step_markov M hM k
  exact measurable_const.mul ((mean_measurable M hM).stronglyMeasurable.integral_kernel
    (κ := M.stepKernelPow M.πe k)).measurable

include hM in
theorem returnTerm_bound (k : ℕ) (x : S × A) : ‖returnTerm M k x‖ ≤ M.γ ^ k * M.Rmax := by
  letI := step_markov M hM k
  unfold returnTerm
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)

include hM in
theorem discounted_return_integral (μ : Measure (S × A)) [IsProbabilityMeasure μ] :
    (∫ x, M.q x ∂μ) = ∑' k, ∫ x, returnTerm M k x ∂μ := by
  change (∫ x, ∑' k, returnTerm M k x ∂μ) = _
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    exact integ_bounded (returnTerm_meas M hM k) (returnTerm_bound M hM k)
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    · intro k
      exact (le_abs_self _).trans (norm_integ_bounded
        (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using returnTerm_bound M hM k x))
    · exact (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax

theorem step_pow_right (k : ℕ) :
    M.stepKernelPow M.πe (k+1) = M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe := by
  induction k with
  | zero => simp [MDP.stepKernelPow]
  | succ k ih =>
    calc
      _ = M.stepKernel M.πe ∘ₖ M.stepKernelPow M.πe (k+1) := rfl
      _ = M.stepKernel M.πe ∘ₖ (M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe) := by rw [ih]
      _ = _ := (Kernel.comp_assoc _ _ _).symm

include hM in
theorem q_bellman_step (x : S × A) :
    M.q x = M.meanReward x + M.γ * ∫ y, M.q y ∂M.stepKernel M.πe x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  letI : IsMarkovKernel (M.stepKernel M.πe) := by unfold MDP.stepKernel; infer_instance
  have hsum : Summable (fun k => returnTerm M k x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x)
      ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm
  let K := M.stepKernel M.πe
  have hzero : returnTerm M 0 x = M.meanReward x := by
    unfold returnTerm
    rw [pow_zero, one_mul, MDP.stepKernelPow, Kernel.id_apply]
    exact integral_dirac' _ _ (mean_measurable M hM).stronglyMeasurable
  have htail (k : ℕ) :
      returnTerm M (k+1) x = M.γ * (∫ y, returnTerm M k y ∂K x) := by
    letI := step_markov M hM (k+1)
    letI := step_markov M hM k
    let κ := M.stepKernelPow M.πe k
    have heq : M.stepKernelPow M.πe (k+1) = κ ∘ₖ K := step_pow_right M k
    have hi : Integrable M.toMDP.meanReward (M.stepKernelPow M.πe (k+1) x) :=
      integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
    rw [heq] at hi
    have hc : (∫ z, M.meanReward z ∂((κ ∘ₖ K) x)) =
        ∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x :=
      Kernel.integral_comp hi
    have hs : (∫ y, returnTerm M k y ∂K x) =
        M.γ ^ k * (∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x) :=
      integral_const_mul (M.γ ^ k) _
    change M.γ ^ (k+1) * (∫ z, M.meanReward z ∂(M.stepKernelPow M.πe (k+1) x)) = _
    rw [heq, hc, hs, pow_succ]
    ring
  calc
    M.q x = returnTerm M 0 x + ∑' k, returnTerm M (k+1) x := tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hsum)
    _ = M.meanReward x + ∑' k, M.γ * (∫ y, returnTerm M k y ∂K x) := by
      simp only [hzero, htail]
    _ = _ := by rw [tsum_mul_left, ← discounted_return_integral M hM (K x)]


include hM in
theorem initial_value_formula : (1-M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  let μ := M.ν0e ⊗ₘ M.πe
  have hmeas : Measurable M.q := by
    change Measurable (fun x => ∑' k, returnTerm M k x)
    exact Measurable.tsum (returnTerm_meas M hM)
  have hbound : ∀ x, ‖M.q x‖ ≤ ∑' k : ℕ, M.γ^k * M.Rmax := by
    intro x
    change ‖∑' k, returnTerm M k x‖ ≤ _
    have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)
  have hq : Integrable M.q μ := integ_bounded hmeas hbound
  have he : (∫ x, M.q x ∂μ) = ∫ s, M.v s ∂M.ν0e := Measure.integral_compProd hq
  rw [← he, discounted_return_integral M hM μ, value_series M hM]
  congr 1
  apply tsum_congr
  intro k
  unfold returnTerm discountedTerms
  rw [integral_const_mul]
  congr 1
  letI := step_markov M hM k
  letI := stateAction_prob M hM k
  have hi : Integrable M.toMDP.meanReward (stateAction M k) :=
    integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
  have heq : stateAction M k = (M.stepKernelPow M.πe k ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [heq] at hi ⊢
  exact (Kernel.integral_comp hi).symm

end OffPolicyDRL.CrossFit.Occupancy
end BellmanPacket

section BiasCorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnBound : ℝ := ∑' k : ℕ, M.γ ^ k * M.Rmax

include hM in
theorem q_bounds : Measurable M.q ∧ ∀ x, ‖M.q x‖ ≤ returnBound M := by
  refine ⟨Measurable.tsum (returnTerm_meas M hM), ?_⟩
  intro x
  change ‖∑' k, returnTerm M k x‖ ≤ returnBound M
  have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)

include hM in
theorem v_bounds : Measurable M.v ∧ ∀ s, ‖M.v s‖ ≤ returnBound M := by
  letI := hM.markov_πe
  have hq := q_bounds M hM
  refine ⟨hq.1.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe) |>.measurable, ?_⟩
  intro s
  change ‖∫ a, M.q (s, a) ∂M.πe s‖ ≤ returnBound M
  exact norm_integ_bounded (Eventually.of_forall fun a => hq.2 (s, a))

include hM in
theorem step_expectation (x : S × A) :
    (∫ y, M.q y ∂M.stepKernel M.πe x) = ∫ s, M.v s ∂M.P x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  let K : Kernel S (S × A) := Kernel.id ×ₖ M.πe
  have hq := q_bounds M hM
  have hI : Integrable M.q ((K ∘ₖ M.P) x) := integ_bounded hq.1 hq.2
  change (∫ y, M.q y ∂(K ∘ₖ M.P) x) = _
  rw [Kernel.integral_comp hI]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change (∫ y : S × A, M.q y ∂(Kernel.id ×ₖ M.πe) s) = M.v s
  rw [Kernel.prod_apply, Kernel.id_apply]
  have hi : Integrable M.q ((Measure.dirac s).prod (M.πe s)) := integ_bounded hq.1 hq.2
  rw [integral_prod M.q hi]
  exact integral_dirac' _ _
    (hq.1.stronglyMeasurable.integral_prod_right' (ν := M.πe s))

noncomputable def bellmanResidual (x : S × A) (z : ℝ × S) : ℝ :=
  z.1 + M.γ * M.v z.2 - M.q x

include hM in
theorem reward_range_on_row (x : S × A) :
    ∀ᵐ z : ℝ × S ∂(M.Rw ×ₖ M.P) x, z.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

include hM in
theorem reward_integrable_on_row (x : S × A) :
    Integrable (Prod.fst : ℝ × S → ℝ) ((M.Rw ×ₖ M.P) x) := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (integrable_const M.Rmax).mono' measurable_fst.aestronglyMeasurable
  filter_upwards [reward_range_on_row M hM x] with z hz
  exact (Real.norm_of_nonneg hz.1).trans_le hz.2

include hM in
theorem bellman_residual_zero (x : S × A) :
    (∫ z, bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0 := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  let μ := (M.Rw ×ₖ M.P) x
  have hR : Integrable (Prod.fst : ℝ × S → ℝ) μ := reward_integrable_on_row M hM x
  have hvb := v_bounds M hM
  have hV : Integrable (fun z : ℝ × S => M.v z.2) μ :=
    integ_bounded (hvb.1.comp measurable_snd) (fun z => hvb.2 z.2)
  have hmapR : μ.map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  have hmapV : μ.map Prod.snd = M.P x := by
    rw [← Kernel.snd_apply, Kernel.snd_prod]
  have hmean : (∫ z : ℝ × S, z.1 ∂μ) = M.meanReward x := by
    conv_rhs => change (∫ r, r ∂M.Rw x); rw [← hmapR]
    exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hnext : (∫ z : ℝ × S, M.v z.2 ∂μ) = ∫ s, M.v s ∂M.P x := by
    conv_rhs => rw [← hmapV]
    exact (integral_map measurable_snd.aemeasurable hvb.1.aestronglyMeasurable).symm
  have hconst : (∫ _ : ℝ × S, M.q x ∂μ) = M.q x := by simp [measureReal_def]
  have hb := q_bellman_step M hM x
  rw [step_expectation M hM] at hb
  change (∫ z : ℝ × S, z.1 + M.γ * M.v z.2 - M.q x ∂μ) = 0
  have hsum : Integrable (fun z : ℝ × S => z.1 + M.γ * M.v z.2) μ :=
    hR.add (hV.const_mul M.γ)
  rw [integral_sub hsum (integrable_const (M.q x)),
    integral_add hR (hV.const_mul M.γ), integral_const_mul, hmean, hnext, hconst]
  exact sub_eq_zero.mpr hb.symm

/-- Keep the observation-state law and change only the action policy. -/
noncomputable def rawActionPolicy : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

include hM in
theorem action_only_change (G : Observation S A → ℝ) (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawActionPolicy M)) :
    Integrable (fun o => M.η o.1 o.2.1 * G o) M.obsLaw ∧
      (∫ o, M.η o.1 o.2.1 * G o ∂M.obsLaw) =
        ∫ x, (G ∘ regroup) x ∂rawActionPolicy M := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun x : S × A => d x.1 x.2) := Kernel.measurable_rnDeriv _ _
  have hpol : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  have hSA : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => d x.1 x.2) = M.ν0b ⊗ₘ M.πe := by
    rw [← Measure.compProd_withDensity hd, hpol]
  have hraw : (rawBehavior M).withDensity (fun x => d x.1.1 x.1.2) = rawActionPolicy M := by
    unfold rawBehavior rawActionPolicy
    exact density_compProd_fst (M.ν0b ⊗ₘ M.πe) (M.ν0b ⊗ₘ M.πb)
      (M.Rw ×ₖ M.P) (fun x : S × A => d x.1 x.2) hd hSA
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  let F : Observation S A → ℝ := fun o => M.η o.1 o.2.1 * G o
  have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hF : Measurable F := (hd.ennreal_toReal.comp hsa).mul hG
  have hf : F ∘ regroup = fun x => (d x.1.1 x.1.2).toReal * (G ∘ regroup) x := rfl
  obtain ⟨hi, he⟩ := integral_of_density (rawBehavior M) (rawActionPolicy M)
    (hd.comp (measurable_fst : Measurable (Prod.fst : RawObservation S A → S × A))) hraw hInt
  change Integrable F ((rawBehavior M).map regroup) ∧
    (∫ o, F o ∂(rawBehavior M).map regroup) = _
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hreg.aemeasurable).2 ?_, ?_⟩
  · rw [hf]; exact hi
  · rw [integral_map hreg.aemeasurable hF.aestronglyMeasurable]
    change (∫ x, (F ∘ regroup) x ∂rawBehavior M) = _
    rw [hf]
    exact he

include hM in
theorem true_q_score (w' : S → ℝ) (hw : Measurable w')
    (hwb : ∃ C : ℝ, ∀ s, |w' s| ≤ C) :
    (∫ o, M.ψ w' M.q o ∂M.obsLaw) = (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.obsLaw := by
    unfold Model.obsLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  obtain ⟨C, hC⟩ := hwb
  have hqb := q_bounds M hM
  have hvb := v_bounds M hM
  let G : Observation S A → ℝ := fun o => w' o.1 * bellmanResidual M (o.1, o.2.1) (o.2.2.1, o.2.2.2)
  have hmSA : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hmR : Measurable (fun o : Observation S A => o.2.2.1) := by fun_prop
  have hmS : Measurable (fun o : Observation S A => o.2.2.2) := by fun_prop
  have hG : Measurable G := (hw.comp measurable_fst).mul
    ((hmR.add (measurable_const.mul (hvb.1.comp hmS))).sub (hqb.1.comp hmSA))
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have reward_ae : ∀ᵐ x : RawObservation S A ∂rawActionPolicy M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawActionPolicy
    exact (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
      (Eventually.of_forall (reward_range_on_row M hM))
  have hi : Integrable (G ∘ regroup) (rawActionPolicy M) := by
    apply (integrable_const (|C| * (M.Rmax + ‖M.γ‖ * returnBound M + returnBound M))).mono'
      (hG.comp hreg).aestronglyMeasurable
    filter_upwards [reward_ae] with x hr
    change ‖w' x.1.1 * bellmanResidual M x.1 x.2‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ((hC x.1.1).trans (le_abs_self C)) ?_ (norm_nonneg _) (abs_nonneg C)
    unfold bellmanResidual
    calc
      _ ≤ ‖x.2.1 + M.γ * M.v x.2.2‖ + ‖M.q x.1‖ := norm_sub_le _ _
      _ ≤ (‖x.2.1‖ + ‖M.γ * M.v x.2.2‖) + ‖M.q x.1‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [Real.norm_of_nonneg hr.1, norm_mul]
        exact add_le_add (add_le_add hr.2 (mul_le_mul_of_nonneg_left (hvb.2 _) (norm_nonneg _))) (hqb.2 _)
  have hexpect : (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = 0 := by
    have hf := Measure.integral_compProd hi
    change (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = _ at hf
    rw [hf]
    calc
      _ = ∫ _ : S × A, (0 : ℝ) ∂(M.ν0b ⊗ₘ M.πe) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (∫ z, w' x.1 * bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0
        rw [integral_const_mul, bellman_residual_zero M hM x, mul_zero]
      _ = _ := integral_zero _ _
  obtain ⟨hW, hEq⟩ := action_only_change M hM G hG hi
  let I := (1 - M.γ) * (∫ s, M.v s ∂M.ν0e)
  have hsplit : M.ψ w' M.q = fun o => I + M.η o.1 o.2.1 * G o := by
    funext o
    unfold Model.ψ G I bellmanResidual
    have hv : M.vOf' M.q = M.v := rfl
    rw [hv]
    ring
  rw [hsplit, integral_add (integrable_const I) hW, hEq, hexpect, add_zero]
  simp [I, measureReal_def]

end OffPolicyDRL.CrossFit.Occupancy
end BiasCorePacket

open MeasureTheory ProbabilityTheory Filter Topology
open OffPolicyDRL.CrossFit

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (w' : S → ℝ) (hw' : Measurable w') (hw'b : ∃ C : ℝ, ∀ s, |w' s| ≤ C) :
    (∫ o, M.ψ w' M.q o ∂M.obsLaw) = (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) ∧
      (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ :=
  ⟨Occupancy.true_q_score M hM w' hw' hw'b, Occupancy.initial_value_formula M hM⟩
