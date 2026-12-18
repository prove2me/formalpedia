-- Prove2me | solution 1 for ProphetLDP.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:40:44.813495+00:00
-- url     : https://prove2.me/submissions/995e73c6-f7de-4498-9fac-07945cce204f

import Definitions.hex_d2.hex_91.Def_ProphetLDP_J
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
open MeasureTheory ProbabilityTheory ProphetLDP
open scoped NNReal ENNReal
private lemma int_input (F : Measure ℝ≥0) (hF : IsValueLaw F) : Integrable (fun x : ℝ≥0 => (x:ℝ)) F := by
  refine ⟨(by fun_prop : Measurable fun x : ℝ≥0 => (x:ℝ)).aestronglyMeasurable,?_⟩
  simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hF.2.lt_top

private lemma int_Xpair {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    Integrable (fun z : ℝ≥0 × Ω => (z.1:ℝ)) (F ⊗ₘ Q) := by
  haveI : IsProbabilityMeasure F := hF.1
  have h : MeasurePreserving Prod.fst (F ⊗ₘ Q) F := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  exact h.integrable_comp_of_integrable (int_input F hF)


open Classical in
private lemma post_reward {Ω : Type*} [MeasurableSpace Ω] (D : Set Ω) (hD : MeasurableSet D) (w : ℝ≥0) (F : Measure ℝ≥0) (hF : IsValueLaw F) (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] :
    (∫⁻ x, ∫⁻ b : Ω, if b ∈ D then (x : ℝ≥0∞) else w ∂Q x ∂F) =
      ∫⁻ z, if z.2 ∈ D then ENNReal.ofReal (posteriorMean F Q z) else (w : ℝ≥0∞) ∂(F ⊗ₘ Q) := by
  classical
  haveI : IsProbabilityMeasure F := hF.1
  let μ := F ⊗ₘ Q
  let m := MeasurableSpace.comap (Prod.snd : ℝ≥0 × Ω → Ω) inferInstance
  letI : MeasurableSpace (ℝ≥0 × Ω) := Prod.instMeasurableSpace
  let B := {z : ℝ≥0 × Ω | z.2 ∈ D}
  have hB : MeasurableSet[m] B := ⟨D,hD,rfl⟩
  have hm : m ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have h0 : 0 ≤ᵐ[μ] (fun z : ℝ≥0 × Ω => (z.1:ℝ)) := ae_of_all _ fun z => z.1.2
  let Y := posteriorMean F Q
  have hY : Integrable Y μ := integrable_condExp
  have hY0 : 0 ≤ᵐ[μ] Y := condExp_nonneg h0
  have he : (∫⁻ z in B, (z.1 : ℝ≥0∞) ∂μ) = ∫⁻ z in B, ENNReal.ofReal (Y z) ∂μ := by
    have hx := ofReal_integral_eq_lintegral_ofReal (int_Xpair F hF Q).integrableOn (ae_restrict_of_ae h0 (s := B))
    have hy := ofReal_integral_eq_lintegral_ofReal (hY.integrableOn (s := B)) (ae_restrict_of_ae hY0)
    rw [← hy]
    erw [setIntegral_condExp hm (int_Xpair F hF Q) hB]
    simpa using hx.symm
  let g (z : ℝ≥0 × Ω) := if z.2 ∈ D then (z.1:ℝ≥0∞) else w
  have hg : Measurable g := Measurable.ite (hm _ hB) (measurable_coe_nnreal_ennreal.comp measurable_fst) measurable_const
  change (∫⁻ x, ∫⁻ b, g (x,b) ∂Q x ∂F) = _
  rw [← Measure.lintegral_compProd hg]
  change (∫⁻ z, B.piecewise (fun z => (z.1 : ℝ≥0∞)) (fun _ => (w:ℝ≥0∞)) z ∂μ) = _
  rw [lintegral_piecewise (hm _ hB), he, ← lintegral_piecewise (hm _ hB)]
  rfl

open Classical in
private noncomputable def reward {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0)
    (Q : Kernel ℝ≥0 Ω) (w : ℝ≥0) (D : Set Ω) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ z, if z ∈ D then (x : ℝ≥0∞) else w ∂Q x ∂F

private lemma attainable {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] (w : ℝ≥0) :
    ∃ D : Set Ω, MeasurableSet D ∧ reward F Q w D = J F Q w := by
  classical
  let m := MeasurableSpace.comap (Prod.snd : ℝ≥0 × Ω → Ω) inferInstance
  letI : MeasurableSpace (ℝ≥0 × Ω) := Prod.instMeasurableSpace
  have hm : Measurable[m] (posteriorMean F Q) := stronglyMeasurable_condExp.measurable
  have hB : MeasurableSet[m] {z | (w:ℝ≥0∞) ≤ ENNReal.ofReal (posteriorMean F Q z)} := by
    letI := m
    exact measurableSet_le measurable_const (ENNReal.measurable_ofReal.comp hm)
  obtain ⟨D,hD,hd⟩ := hB
  refine ⟨D,hD,(post_reward D hD w F hF Q).trans ?_⟩
  apply lintegral_congr
  intro z
  have h := Set.ext_iff.mp hd z
  change z.2 ∈ D ↔ (w:ℝ≥0∞) ≤ _ at h
  rw [if_congr h rfl rfl]
  split <;> rename_i h <;> first | exact (max_eq_left h).symm | exact (max_eq_right (le_of_not_ge h)).symm

private lemma reward_le {Ω : Type*} [MeasurableSpace Ω] (F : Measure ℝ≥0) (hF : IsValueLaw F)
    (Q : Kernel ℝ≥0 Ω) [IsMarkovKernel Q] (w : ℝ≥0) (D : Set Ω) (hD : MeasurableSet D) :
    reward F Q w D ≤ J F Q w := by
  apply (post_reward D hD w F hF Q).le.trans
  apply lintegral_mono
  intro z
  dsimp only
  split <;> first | exact le_max_left _ _ | exact le_max_right _ _

private lemma reward_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (F : Measure ℝ≥0) (Q : Kernel ℝ≥0 Ω) (w : ℝ≥0) {f : Ω → Ω'} (hf : Measurable f)
    (D : Set Ω') (hD : MeasurableSet D) : reward F (Q.map f) w D = reward F Q w (f ⁻¹' D) := by
  classical
  apply lintegral_congr
  intro x
  exact Kernel.lintegral_map Q hf x (Measurable.ite hD measurable_const measurable_const)

theorem solution (ε : ℝ) (he : 0 ≤ ε) (F : Measure ℝ≥0) (hF : IsValueLaw F) (w : ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Kernel ℝ≥0 Ω) (hQ : IsLDP ε Q) :
    ∃ Qt : Kernel ℝ≥0 Bool, IsLDP ε Qt ∧ J F Qt (w : ℝ≥0∞) = J F Q (w : ℝ≥0∞) := by
  classical
  haveI := hQ.1
  obtain ⟨D,hD,heq⟩ := attainable F hF Q w
  let f (z : Ω) : Bool := decide (z ∈ D)
  have htrue : f ⁻¹' {true} = D := by ext z; simp [f]
  have hf : Measurable f := measurable_to_bool (htrue ▸ hD)
  let Qt := Q.map f
  haveI : IsMarkovKernel Qt := Kernel.IsMarkovKernel.map Q hf
  refine ⟨Qt,⟨inferInstance,?_⟩,?_⟩
  · intro x y S hS
    simpa [Qt,Kernel.map_apply' Q hf _ hS] using hQ.2 x y (f ⁻¹' S) (hf hS)
  · obtain ⟨T,hT,hval⟩ := attainable F hF Qt w
    apply le_antisymm
    · rw [← hval,show Qt = Q.map f from rfl,reward_map _ _ _ hf T hT]
      exact reward_le F hF Q w _ (hf hT)
    · rw [← heq,← htrue,← reward_map _ _ _ hf _ (measurableSet_singleton true)]
      exact reward_le F hF Qt w _ (measurableSet_singleton true)
