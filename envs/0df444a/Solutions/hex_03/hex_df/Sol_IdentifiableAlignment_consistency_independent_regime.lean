-- Prove2me | solution 1 for IdentifiableAlignment.consistency_independent_regime
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T10:30:50.94337+00:00
-- url     : https://prove2.me/submissions/bcb0dece-b398-4252-8ab4-8b1372b81585

import Mathlib
import Definitions.hex_29.hex_34.Def_IdentifiableAlignment_Basic

section
open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

namespace AetherConsistency
section
variable {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]

include hfa in
theorem coordIsoA : Isometry (⇑fa) := by
  have speed (c : unitInterval → Za) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
      ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fa ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
    rw [mfderiv_comp_apply t (fa.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
    apply enorm_eq_iff_norm_eq.mpr
    let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
    have h := hfa (c t) v v
    let w := mfderiv (𝓡∂ d) (𝓡∂ d) fa (c t) v
    change inner ℝ v v = inner ℝ w w at h
    simp only [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
  intro x y
  simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
  apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
  · let δ := γ.map fa.continuous
    have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.contMDiff.of_le (by simp)).comp hγ
    refine (iInf₂_le δ hδ).trans ?_
    exact lintegral_mono fun t => (speed γ hγ t).le
  · let δ : Path x y := (γ.map fa.symm.continuous).cast (by simp) (by simp)
    have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.symm.contMDiff.of_le (by simp)).comp hγ
    have he : ⇑fa ∘ ⇑δ = ⇑γ := by funext t; exact fa.apply_symm_apply _
    refine (iInf₂_le δ hδ).trans ?_
    apply lintegral_mono
    intro t
    exact ((speed δ hδ t).symm.trans (congrArg (fun fa : unitInterval → M =>
      ‖mfderiv (𝓡∂ 1) (𝓡∂ d) fa t 1‖ₑ) he)).le
include hfb in
theorem coordIsoB : Isometry (⇑fb) := by
  have speed (c : unitInterval → Zb) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
      ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fb ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
    rw [mfderiv_comp_apply t (fb.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
    apply enorm_eq_iff_norm_eq.mpr
    let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
    have h := hfb (c t) v v
    let w := mfderiv (𝓡∂ d) (𝓡∂ d) fb (c t) v
    change inner ℝ v v = inner ℝ w w at h
    simp only [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
  intro x y
  simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
  apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
  · let δ := γ.map fb.continuous
    have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.contMDiff.of_le (by simp)).comp hγ
    refine (iInf₂_le δ hδ).trans ?_
    exact lintegral_mono fun t => (speed γ hγ t).le
  · let δ : Path x y := (γ.map fb.symm.continuous).cast (by simp) (by simp)
    have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.symm.contMDiff.of_le (by simp)).comp hγ
    have he : ⇑fb ∘ ⇑δ = ⇑γ := by funext t; exact fb.apply_symm_apply _
    refine (iInf₂_le δ hδ).trans ?_
    apply lintegral_mono
    intro t
    exact ((speed δ hδ t).symm.trans (congrArg (fun fb : unitInterval → M =>
      ‖mfderiv (𝓡∂ 1) (𝓡∂ d) fb t 1‖ₑ) he)).le
include hP in
theorem fullSupport : P.support = univ := by
  classical
  obtain ⟨ρ, hρ, hρP⟩ := hP
  have hac : (Measure.hausdorffMeasure d : Measure M) ≪ P := by
    rw [hρP]
    exact withDensity_absolutelyContinuous' hρ.1.continuous.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρ.2 x)).ne')
  apply eq_univ_of_forall
  intro x
  rw [Measure.mem_support_iff_forall]
  intro U hU
  by_contra! hnull
  have hn := hac (le_antisymm hnull bot_le)
  let E := EuclideanSpace ℝ (Fin d)
  let F := extChartAt (𝓡∂ d) x
  letI (z : E) := normedAddCommGroupTangentSpaceVectorSpace z
  letI (z : E) := normedSpaceTangentSpaceVectorSpace z
  haveI : IsContinuousRiemannianBundle E (fun z : M => TangentSpace (𝓡∂ d) z) := by
    obtain ⟨g,hg,he⟩ := (inferInstance : IsContMDiffRiemannianBundle (𝓡∂ d) ∞ E
      (fun z : M => TangentSpace (𝓡∂ d) z)).exists_contMDiff
    exact ⟨g,hg.continuous,he⟩
  obtain ⟨C,hC,hbound⟩ := eventually_enorm_mfderiv_extChartAt_lt (𝓡∂ d) x
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hbound (chart_source_mem_nhds (EuclideanHalfSpace d) x))
  let V := U ∩ Metric.ball x (R/4)
  have hv : V ∈ 𝓝 x := inter_mem hU (Metric.ball_mem_nhds _ (by linarith))
  have lip : LipschitzOnWith C F V := by
    intro a ha b hb
    by_contra! hbad
    have hab : edist a b < ENNReal.ofReal (R/2) := by
      rw [edist_dist]
      apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr
      have := dist_triangle_right a b x
      have ha' := ha.2
      have hb' := hb.2
      change dist a x < R/4 at ha'
      change dist b x < R/4 at hb'
      linarith
    have hh : edist a b < edist (F a) (F b) / C :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hC.ne')) (Or.inl ENNReal.coe_ne_top)).mpr
        (by simpa [mul_comm] using hbad)
    have hl := lt_min hab hh
    rw [IsRiemannianManifold.out (I := 𝓡∂ d)] at hl
    obtain ⟨γ,h0,h1,hγ,hL,-,-⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hl (zero_lt_one : (0:ℝ)<1)
    have inside (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ Metric.ball x R := by
      have hd : edist a (γ t) < ENNReal.ofReal (R/2) := calc
        _ = _ := IsRiemannianManifold.out (I := 𝓡∂ d) _ _
        _ ≤ _ := Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht.1
        _ ≤ _ := Manifold.pathELength_mono le_rfl ht.2
        _ < _ := hL.trans_le (min_le_left _ _)
      rw [edist_dist] at hd
      have hd' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hd
      have ha' := ha.2
      change dist a x < R/4 at ha'
      exact (dist_triangle_left (γ t) x a).trans_lt (by linarith)
    let g := F ∘ γ
    have hg : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ,E) 1 g (Icc 0 1) :=
      contMDiffOn_extChartAt.comp hγ.contMDiffOn (fun t ht => (hball (inside t ht)).2)
    have hlen : edist (F a) (F b) ≤ C * Manifold.pathELength (𝓡∂ d) γ 0 1 := calc
      _ = ‖g 1 - g 0‖ₑ := by rw [edist_comm, edist_eq_enorm_sub]; simp [g,h0,h1]
      _ ≤ _ := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc (contMDiffOn_iff_contDiffOn.mp hg) zero_le_one
      _ = ∫⁻ t in Icc (0:ℝ) 1, ‖mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) g (Icc 0 1) t 1‖ₑ := by
        simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
        rfl
      _ ≤ ∫⁻ t in Icc (0:ℝ) 1, C * ‖mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t 1‖ₑ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hc' := hball (inside t ht)
        rw [show mfderivWithin 𝓘(ℝ) 𝓘(ℝ,E) g (Icc 0 1) t =
          (mfderiv (𝓡∂ d) 𝓘(ℝ,E) F (γ t)).comp (mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t) from
          mfderiv_comp_mfderivWithin t (mdifferentiableAt_extChartAt hc'.2)
            ((hγ.mdifferentiable one_ne_zero).mdifferentiableOn _ ht)
            (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one _ ht))]
        exact (ContinuousLinearMap.le_opENorm (mfderiv (𝓡∂ d) 𝓘(ℝ,E) F (γ t)) ((mfderivWithin 𝓘(ℝ) (𝓡∂ d) γ (Icc 0 1) t) 1)).trans (mul_le_mul_of_nonneg_right hc'.1.le (zero_le))
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    have ht := (ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hC.ne')) (Or.inl ENNReal.coe_ne_top)).mp
      (hL.trans_le (min_le_right _ _))
    exact (not_lt_of_ge hlen) (by simpa [mul_comm] using ht)
  have him := lip.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  have hv0 := measure_mono_null (inter_subset_left : V ⊆ U) hn
  rw [hv0, mul_zero] at him
  have pre := extChartAt_preimage_mem_nhds (I := 𝓡∂ d) hv
  obtain ⟨W,hW,hoW,hxW⟩ := mem_nhds_iff.mp pre
  have hc := extChartAt_target_subset_closure_interior (I := 𝓡∂ d) (F.map_source (mem_extChartAt_source x))
  have hne := mem_closure_iff_nhds.mp hc W (hoW.mem_nhds hxW)
  have hs : W ∩ interior F.target ⊆ F '' V := by
    intro z hz
    exact ⟨F.symm z,hW hz.1,F.right_inv (interior_subset hz.2)⟩
  have hp := (hoW.inter isOpen_interior).measure_pos
    (Measure.hausdorffMeasure (Module.finrank ℝ E)) hne
  rw [show Module.finrank ℝ E = d from finrank_euclideanSpace_fin] at hp
  exact (not_lt_of_ge ((measure_mono hs).trans him)) hp
end
section
variable {M Ω : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
theorem testLaw (μ : Measure M) [IsProbabilityMeasure μ] (X : ℕ → Ω → M)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X Pr) (hl : ∀ i, Pr.map (X i) = μ) (f : M → ℝ)
    (mf : Measurable f) (hf : Integrable f μ) :
    ∀ᵐ ξ ∂Pr, Tendsto (fun n => ∫ x, f x ∂empMeasure (fun i : Fin n => X i ξ))
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  have empInt (n : ℕ) (z : Fin n → M) (f : M → ℝ) :
      ∫ x, f x ∂empMeasure z = (∑ i, f (z i)) / n := by
    unfold empMeasure
    rw [integral_smul_measure, integral_finsetSum_measure (μ := fun i => Measure.dirac (z i)) (f := f) (fun i _ => integrable_dirac (by simp))]
    simp [div_eq_inv_mul]
  have hp : MeasurePreserving (X 0) Pr μ := ⟨hm 0, hl 0⟩
  have eqn (ξ : Ω) (n : ℕ) : (∫ x, f x ∂empMeasure (fun i : Fin n => X i ξ)) =
      (∑ i ∈ Finset.range n, f (X i ξ)) / n := by
    rw [empInt, Fin.sum_univ_eq_sum_range (fun i => f (X i ξ))]
  simp_rw [eqn]
  rw [← hl 0, integral_map (hm 0).aemeasurable mf.aestronglyMeasurable]
  apply strong_law_ae_real (fun i => f ∘ X i)
  · exact hp.integrable_comp_of_integrable hf
  · intro i j hij
    exact (hi.indepFun hij).comp mf mf
  · intro i
    exact (show IdentDistrib (X i) (X 0) Pr Pr from
      ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hl i).trans (hl 0).symm⟩).comp mf
theorem empirical (μ : Measure M) [IsProbabilityMeasure μ] (X : ℕ → Ω → M)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X Pr) (hl : ∀ i, Pr.map (X i) = μ) :
    ∀ᵐ ξ ∂Pr, WeakTendsto (fun n => empMeasure (fun i : Fin n => X i ξ)) μ := by
  classical
  let D := TopologicalSpace.denseSeq C(M, ℝ)
  have single (f : C(M, ℝ)) := (testLaw (Pr := Pr)) μ X hm hi hl f f.continuous.measurable
    ((BoundedContinuousFunction.mkOfCompact f).integrable μ)
  filter_upwards [ae_all_iff.2 (fun k => single (D k))] with ξ hξ
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq C(M, ℝ))
    f.toContinuousMap (ε/3) (by positivity)
  have bound (ν : Measure M) [IsProbabilityMeasure ν] :
      dist (∫ x, f x ∂ν) (∫ x, D k x ∂ν) ≤ dist f.toContinuousMap (D k) := by
    have hg : Integrable (⇑(D k)) ν := (BoundedContinuousFunction.mkOfCompact (D k)).integrable _
    rw [Real.dist_eq, ← integral_sub (f.integrable ν) hg]
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun x => f x - D k x)
      (ae_of_all _ fun x => (ContinuousMap.dist_apply_le_dist (f := f.toContinuousMap) (g := D k) x))
  filter_upwards [Metric.tendsto_nhds.mp (hξ k) (ε/3) (by positivity), eventually_ge_atTop 1] with n hn hn'
  let ν := empMeasure (fun i : Fin n => X i ξ)
  letI : IsProbabilityMeasure ν := ⟨by
    simp [ν, empMeasure, Measure.smul_apply, Measure.finsetSum_apply, Nat.ne_of_gt (show 0 < n by omega)]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (by simp)⟩
  change dist (∫ x, f x ∂ν) (∫ x, f x ∂μ) < ε
  calc
    _ ≤ _ := dist_triangle _ (∫ x, D k x ∂ν) _
    _ ≤ _ := add_le_add (bound ν) (dist_triangle _ (∫ x, D k x ∂μ) _)
    _ < ε := by rw [dist_comm (∫ x, D k x ∂μ)]; linarith [bound μ]
theorem matchCell (α β : Measure M) [IsFiniteMeasure α] [IsFiniteMeasure β] :
    ∃ σ : Measure (M × M), σ.map Prod.fst ≤ α ∧ σ.map Prod.snd ≤ β ∧
      σ univ = min (α univ) (β univ) := by
  classical
  let t := max (α univ) (β univ)
  let σ := t⁻¹ • α.prod β
  have ca : t⁻¹ * α univ ≤ 1 :=
    (mul_le_mul_right (le_max_left _ _) _).trans (ENNReal.inv_mul_le_one t)
  have cb : t⁻¹ * β univ ≤ 1 :=
    (mul_le_mul_right (le_max_right _ _) _).trans (ENNReal.inv_mul_le_one t)
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [show σ.map Prod.fst = (t⁻¹ * β univ) • α by simp [σ, Measure.map_smul, smul_smul]]
    intro S
    simpa [Measure.smul_apply, smul_eq_mul] using mul_le_mul_left cb (α S)
  · rw [show σ.map Prod.snd = (t⁻¹ * α univ) • β by simp [σ, Measure.map_smul, smul_smul]]
    intro S
    simpa [Measure.smul_apply, smul_eq_mul] using mul_le_mul_left ca (β S)
  · change (t⁻¹ • α.prod β) univ = _
    rw [Measure.smul_apply, ← univ_prod_univ, Measure.prod_prod, smul_eq_mul]
    by_cases ha : α univ = 0
    · simp [ha]
    by_cases hb : β univ = 0
    · simp [hb]
    rcases le_total (α univ) (β univ) with h|h
    · rw [min_eq_left h, show t = β univ from max_eq_right h, mul_left_comm,
        ENNReal.inv_mul_cancel hb (measure_ne_top _ _), mul_one]
    · rw [min_eq_right h, show t = α univ from max_eq_left h, ← mul_assoc,
        ENNReal.inv_mul_cancel ha (measure_ne_top _ _), one_mul]
theorem completePartial (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : Measure (M × M)) [IsFiniteMeasure σ] (ha : σ.map Prod.fst ≤ μ) (hb : σ.map Prod.snd ≤ ν) :
    ∃ τ : Measure (M × M), σ + τ ∈ couplings μ ν ∧ τ univ = 1 - σ univ := by
  classical
  let α := μ - σ.map Prod.fst
  let β := ν - σ.map Prod.snd
  let t := 1 - σ univ
  have hα : α univ = t := by simp [α, t, Measure.sub_apply MeasurableSet.univ ha, Measure.map_apply measurable_fst]
  have hβ : β univ = t := by simp [β, t, Measure.sub_apply MeasurableSet.univ hb, Measure.map_apply measurable_snd]
  have eqA : σ.map Prod.fst + α = μ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le ha
  have eqB : σ.map Prod.snd + β = ν := by rw [add_comm]; exact Measure.sub_add_cancel_of_le hb
  by_cases ht : t = 0
  · have za := Measure.measure_univ_eq_zero.mp (hα.trans ht)
    have zb := Measure.measure_univ_eq_zero.mp (hβ.trans ht)
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · simpa [za] using eqA
    · simpa [zb] using eqB
    · simpa [t] using ht.symm
  have inv : t⁻¹ * t = 1 := ENNReal.inv_mul_cancel ht (by dsimp [t]; finiteness)
  let τ := t⁻¹ • α.prod β
  have mA : τ.map Prod.fst = α := by simp [τ, Measure.map_smul, hβ, smul_smul, inv]
  have mB : τ.map Prod.snd = β := by simp [τ, Measure.map_smul, hα, smul_smul, inv]
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, mA, eqA]
  · rw [Measure.map_add _ _ measurable_snd, mB, eqB]
  · change τ univ = t
    rw [← hα, ← mA, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
theorem finePartition (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∃ s : Fin k → Set M, (∀ i, MeasurableSet (s i)) ∧
      Pairwise (fun i j => Disjoint (s i) (s j)) ∧ (⋃ i, s i) = univ ∧
      ∀ i x, x ∈ s i → ∀ y ∈ s i, dist x y < ε := by
  classical
  have hr := half_pos he
  obtain ⟨t,ht⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun x => Metric.ball x (ε/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x,Metric.mem_ball_self hr⟩)
  let e := t.equivFin
  let U (i : Fin t.card) := Metric.ball ((e.symm i).val) (ε/2)
  refine ⟨_,disjointed U,?_,disjoint_disjointed U,?_,?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => Metric.isOpen_ball.measurableSet.compl)
  · rw [iUnion_disjointed, eq_univ_iff_forall]
    intro x
    obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hy',hyx⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨e ⟨y,hy'⟩, by simpa [U] using hyx⟩
  · intro i x hx y hy
    have hx' : dist x (e.symm i).val < ε/2 := disjointed_subset U i hx
    have hy' : dist y (e.symm i).val < ε/2 := disjointed_subset U i hy
    linarith [dist_triangle_right x y (e.symm i).val]
theorem partitionCoupling (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : ℕ} (s : Fin k → Set M) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j))) (hu : ⋃ i, s i = univ) :
    ∃ σ τ : Measure (M × M), σ + τ ∈ couplings μ ν ∧
      (∀ᵐ p ∂σ, ∃ i, p.1 ∈ s i ∧ p.2 ∈ s i) ∧
      τ univ = 1 - ∑ i, min (μ (s i)) (ν (s i)) := by
  classical
  choose γ ha hb mass using fun i => (matchCell) (μ.restrict (s i)) (ν.restrict (s i))
  haveI (i : Fin k) : IsFiniteMeasure (γ i) := ⟨by
    rw [mass, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact (min_le_left _ _).trans_lt (measure_lt_top _ _)⟩
  have total (ρ : Measure M) : ∑ i, ρ.restrict (s i) = ρ := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd hs, hu, Measure.restrict_univ]
  let σ := ∑ i, γ i
  have ha' : σ.map Prod.fst ≤ μ := by
    rw [← total μ, show σ.map Prod.fst = ∑ i, (γ i).map Prod.fst by
      simp [σ, Measure.map_finset_sum' measurable_fst.aemeasurable]]
    exact Finset.sum_le_sum fun i _ => ha i
  have hb' : σ.map Prod.snd ≤ ν := by
    rw [← total ν, show σ.map Prod.snd = ∑ i, (γ i).map Prod.snd by
      simp [σ, Measure.map_finset_sum' measurable_snd.aemeasurable]]
    exact Finset.sum_le_sum fun i _ => hb i
  obtain ⟨τ,hc,hm⟩ := (completePartial) μ ν σ ha' hb'
  refine ⟨σ,τ,hc,?_,?_⟩
  · change ∀ᵐ p ∂∑ i, γ i, _
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro i
    have hf : ∀ᵐ x ∂(γ i).map Prod.fst, x ∈ s i := ae_mono (ha i) (ae_restrict_mem (hs i))
    have hg : ∀ᵐ x ∂(γ i).map Prod.snd, x ∈ s i := ae_mono (hb i) (ae_restrict_mem (hs i))
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hf,
      ae_of_ae_map measurable_snd.aemeasurable hg] with p hp hq using ⟨i,hp,hq⟩
  · simpa [σ, Measure.finsetSum_apply, mass] using hm
theorem realGap (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f : BoundedContinuousFunction ℝ ℝ) (L : NNReal) (hL : LipschitzWith L f) :
    ENNReal.ofReal (((∫ x, f x ∂α) - ∫ x, f x ∂β)^2) ≤
      ENNReal.ofReal (((L : ℝ)+1)^2) * w2sq α β := by
  classical
  clear * - α β f L hL
  let K := ((L : ℝ)+1)^2
  have hK : 0 < K := by dsimp [K]; positivity
  change _ ≤ ENNReal.ofReal K * w2sq α β
  unfold w2sq
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  intro γ
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hK).ne' ENNReal.ofReal_ne_top]
  apply le_iInf
  intro hc
  haveI : IsProbabilityMeasure (γ.map Prod.fst) := by rw [hc.1]; infer_instance
  haveI : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map Prod.fst
  let a := f.compContinuous (⟨Prod.fst,continuous_fst⟩ : C(ℝ × ℝ,ℝ))
  let b := f.compContinuous (⟨Prod.snd,continuous_snd⟩ : C(ℝ × ℝ,ℝ))
  let g := a-b
  have hg : MemLp (⇑g) 2 γ := MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (ae_of_all _ g.norm_coe_le_norm)
  have mean : (∫ x, g x ∂γ) = (∫ x, f x ∂α) - ∫ x, f x ∂β := by
    change (∫ x, a x - b x ∂γ) = _
    rw [integral_sub (a.integrable γ) (b.integrable γ), ← hc.1, ← hc.2,
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  have var := variance_nonneg (⇑g) γ
  rw [variance_eq_sub hg] at var
  have hsq : (∫ x, g x ∂γ)^2 ≤ ∫ x, (g x)^2 ∂γ := sub_nonneg.mp var
  rw [← mean]
  refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal ((g z)^2) ≤ ENNReal.ofReal K * ENNReal.ofReal ((z.1-z.2)^2)
  rw [← ENNReal.ofReal_mul hK.le]
  apply ENNReal.ofReal_le_ofReal
  change (f z.1 - f z.2)^2 ≤ ((L:ℝ)+1)^2 * (z.1-z.2)^2
  have h := hL.dist_le_mul z.1 z.2
  rw [Real.dist_eq,Real.dist_eq] at h
  calc
    _ = |f z.1 - f z.2|^2 := (sq_abs _).symm
    _ ≤ (((L:ℝ)+1) * |z.1-z.2|)^2 := by
      apply pow_le_pow_left₀ (abs_nonneg _)
      nlinarith [abs_nonneg (z.1-z.2)]
    _ = _ := by rw [mul_pow,sq_abs]
end
end AetherConsistency
end IdentifiableAlignment
open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

namespace AlignmentStages
section
variable {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (Xa : ℕ → Ω → Za) (Xb : ℕ → Ω → Zb) (hXam : ∀ i, Measurable (Xa i))
    (hXbm : ∀ j, Measurable (Xb j)) (hXaind : iIndepFun Xa Pr) (hXbind : iIndepFun Xb Pr)
    (hXab : IndepFun (fun ξ i => Xa i ξ) (fun ξ j => Xb j ξ) Pr)
    (hXalaw : ∀ i, Pr.map (Xa i) = latentLaw P fa) (hXblaw : ∀ j, Pr.map (Xb j) = latentLaw P fb)
    (𝒯 : Set C(Za, Zb)) (h𝒯 : IsCompact 𝒯) (hA𝒯 : ∃ T ∈ 𝒯, ⇑T = alignMap fa fb)
variable [CompactSpace Za] [CompactSpace Zb] (A : C(Za,Zb)) (hA : A ∈ 𝒯) (he : ⇑A = alignMap fa fb)
include Za Zb in
theorem ldd_le_gw :
    ∀ {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν), lddLP μ ν η ≤ gwCost η := by
  classical
  have result {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν) : lddLP μ ν η ≤ gwCost η := by
    have cmp (p : Za × Zb) : lddCost μ ν p.1 p.2 ≤
        ∫⁻ q : Za × Zb, ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2) ∂η := by
      let f := fun q : Za × Zb => (dist p.1 q.1, dist p.2 q.2)
      have hf : Measurable f := by dsimp [f]; fun_prop
      have hγ : η.map f ∈ couplings (distLaw μ p.1) (distLaw ν p.2) := by
        constructor
        · rw [Measure.map_map measurable_fst hf, distLaw, ← hc.1, Measure.map_map (show Measurable (dist p.1) from measurable_const.dist measurable_id) measurable_fst]
          rfl
        · rw [Measure.map_map measurable_snd hf, distLaw, ← hc.2, Measure.map_map (show Measurable (dist p.2) from measurable_const.dist measurable_id) measurable_snd]
          rfl
      unfold lddCost w2sq
      refine (iInf₂_le (η.map f) hγ).trans ?_
      rw [lintegral_map (f := fun z : ℝ × ℝ => ENNReal.ofReal ((z.1-z.2)^2)) (by fun_prop) hf]
    exact lintegral_mono cmp
  exact @result
include Za Zb in
theorem fused_le_gw :
    ∀ (ldd_le_gw : ∀ {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν), lddLP μ ν η ≤ gwCost η),
    ∀ {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν) {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1), fusedCost β μ ν η ≤ gwCost η := by
  classical
  intro ldd_le_gw
  have result {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν) {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1) :
    fusedCost β μ ν η ≤ gwCost η := by
    unfold fusedCost
    calc
      _ ≤ ENNReal.ofReal (1 - β) * gwCost η + ENNReal.ofReal β * gwCost η :=
        add_le_add le_rfl (mul_le_mul_right (ldd_le_gw hc) _)
      _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hb') hb]; simp
  exact @result
include Za Zb in
theorem gwCont :
    Continuous (fun μ : ProbabilityMeasure (Za × Zb) => gwCost (μ : Measure (Za × Zb))) := by
  classical
  exact by
    let F : C((Za × Zb) × (Za × Zb), NNReal) :=
      ⟨fun p => (Real.toNNReal ((dist p.1.1 p.2.1 - dist p.1.2 p.2.2)^2)), by fun_prop⟩
    have heq (μ : ProbabilityMeasure (Za × Zb)) :
        gwCost (μ : Measure (Za × Zb)) = ∫⁻ p, F p ∂(μ.prod μ : Measure ((Za × Zb) × (Za × Zb))) := by
      exact (lintegral_prod (μ := (μ : Measure (Za × Zb))) (ν := (μ : Measure (Za × Zb)))
        (fun p => (F p : ℝ≥0∞)) (by fun_prop)).symm
    simp_rw [heq]
    exact (ProbabilityMeasure.continuous_lintegral_continuousMap F).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
include M P fa fb Ω Pr Xa Xb hXam hXbm hXaind hXbind in
theorem cellMass :
    ∀ (lawa : ∀ (i : ℕ), Pr.map (⇑fa ∘ Xa i) = P),
    ∀ (lawb : ∀ (i : ℕ), Pr.map (⇑fb ∘ Xb i) = P),
    let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
    let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
    ∀ (s : Set M) (hs : MeasurableSet s), ∀ᵐ ξ ∂Pr, Tendsto (fun n => (μa ξ n).real s) atTop (𝓝 (P.real s)) ∧
      Tendsto (fun n => (μb ξ n).real s) atTop (𝓝 (P.real s)) := by
  classical
  intro lawa lawb μa μb
  have result (s : Set M) (hs : MeasurableSet s) :
    ∀ᵐ ξ ∂Pr, Tendsto (fun n => (μa ξ n).real s) atTop (𝓝 (P.real s)) ∧
      Tendsto (fun n => (μb ξ n).real s) atTop (𝓝 (P.real s)) := by
    let f : M → ℝ := s.indicator 1
    have mf : Measurable f := measurable_one.indicator hs
    have hf : Integrable f P := (integrable_const (1 : ℝ)).indicator hs
    have ha := (AetherConsistency.testLaw (Pr := Pr)) P _ (fun i => fa.continuous.measurable.comp (hXam i))
      (hXaind.comp (fun _ => ⇑fa) (fun _ => fa.continuous.measurable)) lawa f mf hf
    have hb := (AetherConsistency.testLaw (Pr := Pr)) P _ (fun i => fb.continuous.measurable.comp (hXbm i))
      (hXbind.comp (fun _ => ⇑fb) (fun _ => fb.continuous.measurable)) lawb f mf hf
    simpa only [μa, μb, Function.comp_apply, f, integral_indicator_one hs] using ha.and hb
  exact @result
include M P fa fb Ω Pr Xa Xb in
theorem recoverAt :
    let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
    let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
    ∀ (cellMass : ∀ (s : Set M) (hs : MeasurableSet s), ∀ᵐ ξ ∂Pr, Tendsto (fun n => (μa ξ n).real s) atTop (𝓝 (P.real s)) ∧
      Tendsto (fun n => (μb ξ n).real s) atTop (𝓝 (P.real s))),
    ∀ (empProb : ∀ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → M), IsProbabilityMeasure (empMeasure z)),
    ∀ (r : ℝ) (hr : 0 < r), ∀ᵐ ξ ∂Pr, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
      ∃ plan ∈ couplings (μa ξ n) (μb ξ n), plan {p : M × M | r ≤ dist p.1 p.2} < δ := by
  classical
  intro μa μb cellMass empProb
  have result (r : ℝ) (hr : 0 < r) :
    ∀ᵐ ξ ∂Pr, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
      ∃ plan ∈ couplings (μa ξ n) (μb ξ n), plan {p : M × M | r ≤ dist p.1 p.2} < δ := by
    obtain ⟨k,s,hs,hd,hu,hdiam⟩ := (AetherConsistency.finePartition (M := M)) r hr
    filter_upwards [ae_all_iff.2 (fun i => cellMass (s i) (hs i))] with ξ hx
    intro δ hδ
    have mass (i : Fin k) : Tendsto (fun n => min (μa ξ n (s i)) (μb ξ n (s i)))
        atTop (𝓝 (P (s i))) := by
      have hm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx i).1.min (hx i).2)
      simp only [min_self, ofReal_measureReal (measure_ne_top P (s i))] at hm
      apply hm.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      letI : IsProbabilityMeasure (μa ξ n) := empProb hn _
      letI : IsProbabilityMeasure (μb ξ n) := empProb hn _
      simp only [Function.comp_apply, ENNReal.ofReal_min, ofReal_measureReal (measure_ne_top (μa ξ n) (s i)),
        ofReal_measureReal (measure_ne_top (μb ξ n) (s i))]
    have total : ∑ i, P (s i) = 1 := by
      simpa [measure_iUnion hd hs, tsum_fintype] using (congrArg P hu)
    have sum := tendsto_finsetSum Finset.univ (fun i _ => mass i)
    rw [total] at sum
    have rem := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) sum (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at rem
    filter_upwards [rem.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with n hn hn'
    letI : IsProbabilityMeasure (μa ξ n) := empProb hn' _
    letI : IsProbabilityMeasure (μb ξ n) := empProb hn' _
    obtain ⟨σ,τ,hc,hσ,hτ⟩ := (AetherConsistency.partitionCoupling) (μa ξ n) (μb ξ n) s hs hd hu
    refine ⟨σ+τ,hc,?_⟩
    have hz : σ {p : M × M | r ≤ dist p.1 p.2} = 0 := by
      have near : ∀ᵐ p ∂σ, dist p.1 p.2 < r := by
        filter_upwards [hσ] with p hp
        obtain ⟨i,hi,hj⟩ := hp
        exact hdiam i _ hi _ hj
      simpa only [not_lt] using ae_iff.mp near
    rw [Measure.add_apply, hz, zero_add]
    exact (measure_mono (subset_univ _)).trans_lt (hτ.trans_lt hn)
  exact @result
include M P fa fb Ω Pr Xa Xb in
theorem concentrated :
    let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
    let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
    ∀ (recoverAt : ∀ (r : ℝ) (hr : 0 < r), ∀ᵐ ξ ∂Pr, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
      ∃ plan ∈ couplings (μa ξ n) (μb ξ n), plan {p : M × M | r ≤ dist p.1 p.2} < δ),
    ∀ᵐ ξ ∂Pr, ∃ (plan : ℕ → Measure (M × M)) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < r n) ∧
    (∀ᶠ n in atTop, plan n ∈ couplings (μa ξ n) (μb ξ n) ∧
      plan n {p | r n ≤ dist p.1 p.2} < ENNReal.ofReal (r n)) := by
  classical
  intro μa μb recoverAt
  exact by
    let u (k : ℕ) : ℝ := 1 / (k+1)
    have hu (k : ℕ) : 0 < u k := by dsimp [u]; positivity
    filter_upwards [ae_all_iff.2 (fun k => recoverAt (u k) (hu k))] with ξ hx
    let Q (k n : ℕ) := ∃ plan ∈ couplings (μa ξ n) (μb ξ n),
      plan {p : M × M | u k ≤ dist p.1 p.2} < ENNReal.ofReal (u k)
    have hQ (k : ℕ) : ∀ᶠ n in atTop, Q k n :=
      hx k _ (ENNReal.ofReal_pos.mpr (hu k))
    let K (n : ℕ) := Nat.findGreatest (fun k => Q k n) n
    have hK : Tendsto K atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k, hQ k] with n hn h using Nat.le_findGreatest hn h
    let plan (n : ℕ) := if h : Q (K n) n then h.choose else 0
    refine ⟨plan,fun n => u (K n),tendsto_one_div_add_atTop_nhds_zero_nat.comp hK,fun n => hu _,?_⟩
    filter_upwards [hQ 0] with n hn
    have h : Q (K n) n := Nat.findGreatest_spec (P := fun k => Q k n) (Nat.zero_le n) hn
    simpa only [plan, dif_pos h] using h.choose_spec
include M he in
theorem projectionLP :
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    ∀ (η : Measure (M × M)) (t : ℝ) (ht : 0 < t), levyProkhorovEDist η ((η.map Prod.fst).map G) ≤
      max (ENNReal.ofReal t) (η {p | t ≤ dist p.2 p.1}) := by
  classical
  intro G mG
  have result (η : Measure (M × M)) (t : ℝ) (ht : 0 < t) :
    levyProkhorovEDist η ((η.map Prod.fst).map G) ≤
      max (ENNReal.ofReal t) (η {p | t ≤ dist p.2 p.1}) := by
    clear * - η ht mG G
    let T : M × M → M × M := G ∘ Prod.fst
    let E := {p : M × M | t ≤ dist p.2 p.1}
    have mt : Measurable T := mG.comp measurable_fst
    rw [Measure.map_map mG measurable_fst]
    apply levyProkhorovEDist_le_of_forall
    intro ε S hε hfin hs
    have htε := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin.ne).mp ((le_max_left _ _).trans_lt hε)
    have hE : η E ≤ ε := (le_max_right _ _).trans hε.le
    have near (p : M × M) (hp : p ∉ E) : dist p (T p) < ε.toReal := by
      change max (dist p.1 p.1) (dist p.2 p.1) < _
      simpa [dist_nonneg] using (show dist p.2 p.1 < ε.toReal from
        (lt_of_not_ge hp).trans htε)
    rw [Measure.map_apply mt Metric.isOpen_thickening.measurableSet, Measure.map_apply mt hs]
    constructor
    · have incl : S ⊆ T ⁻¹' Metric.thickening ε.toReal S ∪ E := by
        intro p hp
        by_cases he : p ∈ E
        · exact Or.inr he
        · left
          change T p ∈ Metric.thickening ε.toReal S
          apply (Metric.mem_thickening_iff (x := T p) (E := S) (δ := ε.toReal)).2
          exact ⟨p,hp,(dist_comm (T p) p).trans_lt (near p he)⟩
      exact (measure_mono incl).trans ((measure_union_le _ _).trans (add_le_add_right hE _))
    · have incl : T ⁻¹' S ⊆ Metric.thickening ε.toReal S ∪ E := by
        intro p hp
        by_cases he : p ∈ E
        · exact Or.inr he
        · left
          apply (Metric.mem_thickening_iff (x := p) (E := S) (δ := ε.toReal)).2
          exact ⟨T p,hp,near p he⟩
      exact (measure_mono incl).trans ((measure_union_le _ _).trans (add_le_add_right hE _))
  exact @result
include M P fa fb Ω Pr Xa Xb hXam hXaind in
theorem modelRecovery :
    ∀ (lawa : ∀ (i : ℕ), Pr.map (⇑fa ∘ Xa i) = P),
    let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
    let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
    ∀ (empProb : ∀ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → M), IsProbabilityMeasure (empMeasure z)),
    ∀ (concentrated : ∀ᵐ ξ ∂Pr, ∃ (plan : ℕ → Measure (M × M)) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < r n) ∧
    (∀ᶠ n in atTop, plan n ∈ couplings (μa ξ n) (μb ξ n) ∧
      plan n {p | r n ≤ dist p.1 p.2} < ENNReal.ofReal (r n))),
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    ∀ (projectionLP : ∀ (η : Measure (M × M)) (t : ℝ) (ht : 0 < t), levyProkhorovEDist η ((η.map Prod.fst).map G) ≤
      max (ENNReal.ofReal t) (η {p | t ≤ dist p.2 p.1})),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (M × M),
    Tendsto q atTop (𝓝 diag) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (μa ξ (n+1)) (μb ξ (n+1)) := by
  classical
  intro lawa μa μb empProb concentrated G mG projectionLP pp diag
  exact by
    filter_upwards [concentrated, (AetherConsistency.empirical (Pr := Pr)) P _ (fun i => fa.continuous.measurable.comp (hXam i))
      (hXaind.comp (fun _ => ⇑fa) (fun _ => fa.continuous.measurable)) lawa] with ξ hc hx
    obtain ⟨plan,r,hr,hpos,hh⟩ := hc
    let a (n : ℕ) : ProbabilityMeasure M := ⟨μa ξ (n+1),empProb (Nat.le_add_left 1 n) _⟩
    have ha : Tendsto a atTop (𝓝 pp) := by
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      exact (hx f).comp (tendsto_add_atTop_nat 1)
    let q (n : ℕ) : ProbabilityMeasure (M × M) := if h : IsProbabilityMeasure (plan (n+1))
      then ⟨plan (n+1),h⟩ else diag
    have hh' := (tendsto_add_atTop_nat 1).eventually hh
    have good : ∀ᶠ n in atTop, (q n).toMeasure = plan (n+1) ∧
        plan (n+1) ∈ couplings (μa ξ (n+1)) (μb ξ (n+1)) ∧
        plan (n+1) {p | r (n+1) ≤ dist p.1 p.2} < ENNReal.ofReal (r (n+1)) := by
      filter_upwards [hh'] with n hn
      have hc' := hn.1
      haveI : IsProbabilityMeasure ((plan (n+1)).map Prod.fst) := by
        rw [hc'.1]; exact (a n).prop
      have hp := Measure.isProbabilityMeasure_of_map (μ := plan (n+1)) Prod.fst
      exact ⟨by simp [q,hp], hn⟩
    refine ⟨q,?_,good.mono fun n hn => hn.1.symm ▸ hn.2.1⟩
    let m := LevyProkhorov.probabilityMeasureHomeomorph (Ω := M × M)
    have hdiag := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous a pp ha
      (show Continuous G from continuous_id.prodMk continuous_id)
    apply m.isEmbedding.tendsto_nhds_iff.mpr
    apply (m.continuous.continuousAt.tendsto.comp hdiag).congr_dist
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hr.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun _ => dist_nonneg) 
    filter_upwards [good] with n hn
    rw [dist_comm]
    change (levyProkhorovEDist (q n).toMeasure ((μa ξ (n+1)).map G)).toReal ≤ r (n+1)
    rw [hn.1]
    have bound := projectionLP (plan (n+1)) _ (hpos (n+1))
    rw [hn.2.1.1] at bound
    have ht : plan (n+1) {p | r (n+1) ≤ dist p.2 p.1} ≤ ENNReal.ofReal (r (n+1)) := by
      simpa only [dist_comm _ _] using hn.2.2.le
    rw [max_eq_left ht] at bound
    simpa [ENNReal.toReal_ofReal (hpos _).le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
include M Za Zb P fa fb in
theorem aligned_eq :
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb) := by
  classical
  intro G mG pp diag coords hcoords aligned
  exact by
    change (P.map G).map coords = (P.map fa.symm).map _
    rw [Measure.map_map hcoords.measurable mG,
      Measure.map_map (show Measurable (fun x : Za => (x,alignMap fa fb x)) from
        measurable_id.prodMk (fb.symm.continuous.comp fa.continuous).measurable) fa.symm.continuous.measurable]
    congr 1
    funext x
    simp [coords,G,Function.comp_def,alignMap]
include M Za Zb P fa fb Ω Pr Xa Xb in
theorem recovery :
    let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
    let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    ∀ (modelRecovery : ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (M × M),
    Tendsto q atTop (𝓝 diag) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (μa ξ (n+1)) (μb ξ (n+1))),
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (Za × Zb),
    Tendsto q atTop (𝓝 aligned) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (empMeasure (fun i : Fin (n+1) => Xa i ξ))
        (empMeasure (fun j : Fin (n+1) => Xb j ξ)) := by
  classical
  intro μa μb G mG pp diag modelRecovery coords hcoords aligned
  exact by
    filter_upwards [modelRecovery] with ξ hx
    obtain ⟨q,hq,hc⟩ := hx
    refine ⟨_,ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq hcoords,?_⟩
    filter_upwards [hc] with n hn
    change ((q n).toMeasure.map coords) ∈ couplings _ _
    constructor
    · rw [Measure.map_map measurable_fst hcoords.measurable]
      change (q n).toMeasure.map (⇑fa.symm ∘ Prod.fst) = _
      rw [← Measure.map_map fa.symm.continuous.measurable measurable_fst, hn.1]
      simp [μa, empMeasure, Measure.map_smul, Measure.map_finset_sum' fa.symm.continuous.measurable.aemeasurable,
        Measure.map_dirac' fa.symm.continuous.measurable]
    · rw [Measure.map_map measurable_snd hcoords.measurable]
      change (q n).toMeasure.map (⇑fb.symm ∘ Prod.snd) = _
      rw [← Measure.map_map fb.symm.continuous.measurable measurable_snd, hn.2]
      simp [μb, empMeasure, Measure.map_smul, Measure.map_finset_sum' fb.symm.continuous.measurable.aemeasurable,
        Measure.map_dirac' fb.symm.continuous.measurable]
include Za Zb in
theorem graph :
    ∀ (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T), inducedCoupling μ T ∈ couplings μ ν := by
  classical
  have result (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
    inducedCoupling μ T ∈ couplings μ ν := by
    have hm : Measurable (fun x => (x, T x)) := measurable_id.prodMk h.2.1.continuous.measurable
    constructor
    · unfold inducedCoupling
      rw [Measure.map_map measurable_fst hm]
      exact Measure.map_id
    · unfold inducedCoupling
      rw [Measure.map_map measurable_snd hm]
      exact h.2.2
  exact @result
include M Za Zb P fa fb in
theorem conj :
    ∀ (H : Isometry (⇑fa) ∧ Isometry (⇑fb)),
    ∀ (hia : Isometry (⇑fa.symm)),
    ∀ (hib : Isometry (⇑fb.symm)),
    ∀ (ma : (latentLaw P fa).map fa = P),
    ∀ (mb : (latentLaw P fb).map fb = P),
    ∀ (T : Za → Zb), IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
    ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa := by
  classical
  intro H hia hib ma mb
  have result (T : Za → Zb) : IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
    ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa := by
    constructor
    · rintro ⟨bij, hi, hm⟩
      refine ⟨⇑fb ∘ T ∘ ⇑fa.symm, ⟨fb.bijective.comp (bij.comp fa.symm.bijective),
        H.2.comp (hi.comp hia), ?_⟩, ?_⟩
      · rw [← Measure.map_map fb.continuous.measurable (hi.continuous.measurable.comp fa.symm.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.symm.continuous.measurable]
        change ((latentLaw P fa).map T).map fb = P
        rw [hm, mb]
      · ext x
        simp [Function.comp_def]
    · rintro ⟨S, ⟨bij, hi, hm⟩, rfl⟩
      refine ⟨fb.symm.bijective.comp (bij.comp fa.bijective), hib.comp (hi.comp H.1), ?_⟩
      rw [← Measure.map_map fb.symm.continuous.measurable (hi.continuous.measurable.comp fa.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.continuous.measurable, ma, hm]
      rfl
  exact @result
include Za Zb in
theorem zero_gw :
    ∀ (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T), gwCost (inducedCoupling μ T) = 0 := by
  classical
  have result (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T) :
    gwCost (inducedCoupling μ T) = 0 := by
    have hg : ∀ᵐ p ∂(inducedCoupling μ T), p.2 = T p.1 := by
      apply (ae_map_iff (measurable_id.prodMk h.2.1.continuous.measurable).aemeasurable
        (isClosed_eq continuous_snd (h.2.1.continuous.comp continuous_fst)).measurableSet).mpr
      exact Eventually.of_forall fun _ => rfl
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with p hp
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hg] with q hq
    simp [hp, hq, h.2.1.dist_eq]
  exact @result
include M Za Zb P fa fb he in
theorem popGW :
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ (aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb)),
    ∀ (conj : ∀ (T : Za → Zb), IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
    ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa),
    ∀ (supportP : P.support = univ),
    ∀ (η : Measure (Za × Zb)) (hr : SymmetryBreaking P)
    (hc : η ∈ couplings (latentLaw P fa) (latentLaw P fb)) (hη : gwCost η = 0), η = aligned.toMeasure := by
  classical
  intro G mG pp diag coords hcoords aligned aligned_eq conj supportP
  have result (η : Measure (Za × Zb)) (hr : SymmetryBreaking P)
    (hc : η ∈ couplings (latentLaw P fa) (latentLaw P fb)) (hη : gwCost η = 0) :
    η = aligned.toMeasure := by
    suffices ex : ∃ T, IsMMIso (latentLaw P fa) (latentLaw P fb) T ∧ η = inducedCoupling (latentLaw P fa) T by
      obtain ⟨T,hT,rfl⟩ := ex
      obtain ⟨S,hS,rfl⟩ := (conj T).mp hT
      rw [hr S hS, aligned_eq]
      rfl
    haveI : IsProbabilityMeasure (η.map Prod.fst) := by
      rw [hc.1]
      exact Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable
    haveI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_of_map Prod.fst
    let D (p q : Za × Zb) := ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2)
    have hm : Measurable (Function.uncurry D) := by unfold D Function.uncurry; fun_prop
    have hz1 := (lintegral_eq_zero_iff (Measurable.lintegral_prod_right hm)).mp hη
    have onSupport : ∀ p ∈ η.support, ∀ q ∈ η.support, dist p.1 q.1 = dist p.2 q.2 := by
      have ae1 : ∀ᵐ p ∂η, ∀ q ∈ η.support, dist p.1 q.1 = dist p.2 q.2 := by
        filter_upwards [hz1] with p hp
        have ae2 := (lintegral_eq_zero_iff (f := D p) (by unfold D; fun_prop)).mp hp
        apply η.support_subset_of_isClosed (t := {q | dist p.1 q.1 = dist p.2 q.2})
          (isClosed_eq (continuous_const.dist continuous_fst) (continuous_const.dist continuous_snd))
        filter_upwards [ae2] with q hq
        change ENNReal.ofReal ((dist p.1 q.1 - dist p.2 q.2)^2) = 0 at hq
        exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
          (le_antisymm (ENNReal.ofReal_eq_zero.mp hq) (sq_nonneg _)))
      intro p hp q hq
      apply η.support_subset_of_isClosed (t := {p | dist p.1 q.1 = dist p.2 q.2})
        (isClosed_eq (continuous_fst.dist continuous_const) (continuous_snd.dist continuous_const)) _ hp
      filter_upwards [ae1] with r hr using hr q hq
    suffices full : P.support = univ by
      have proj (U : Set Za) (hU : IsClosed U) (hu : U ∈ ae (latentLaw P fa)) : ∀ x, x ∈ U := by
        have hh := (ae_map_iff fa.symm.continuous.measurable.aemeasurable hU.measurableSet).mp hu
        have hs := P.support_subset_of_isClosed (hU.preimage fa.symm.continuous) hh
        intro x
        simpa using hs (show fa x ∈ P.support by rw [full]; trivial)
      have projb (U : Set Zb) (hU : IsClosed U) (hu : U ∈ ae (latentLaw P fb)) : ∀ x, x ∈ U := by
        have hh := (ae_map_iff fb.symm.continuous.measurable.aemeasurable hU.measurableSet).mp hu
        have hs := P.support_subset_of_isClosed (hU.preimage fb.symm.continuous) hh
        intro x
        simpa using hs (show fb x ∈ P.support by rw [full]; trivial)
      have covA : ∀ x, x ∈ Prod.fst '' η.support := by
        apply proj _ ((η.isClosed_support.isCompact.image continuous_fst).isClosed)
        rw [← hc.1]
        apply (ae_map_iff measurable_fst.aemeasurable
          ((η.isClosed_support.isCompact.image continuous_fst).isClosed.measurableSet)).mpr
        filter_upwards [η.support_mem_ae] with p hp using mem_image_of_mem _ hp
      have covB : ∀ y, y ∈ Prod.snd '' η.support := by
        apply projb _ ((η.isClosed_support.isCompact.image continuous_snd).isClosed)
        rw [← hc.2]
        apply (ae_map_iff measurable_snd.aemeasurable
          ((η.isClosed_support.isCompact.image continuous_snd).isClosed.measurableSet)).mpr
        filter_upwards [η.support_mem_ae] with p hp using mem_image_of_mem _ hp
      classical
      let T (x : Za) : Zb := (covA x).choose.2
      have hT (x : Za) : (x,T x) ∈ η.support := by
        obtain ⟨hs,he⟩ := (covA x).choose_spec
        exact (congrArg (fun z => (z,T x)) he) ▸ hs
      have hi : Isometry T := Isometry.of_dist_eq fun x y => (onSupport _ (hT x) _ (hT y)).symm
      have eqT (p : Za × Zb) (hp : p ∈ η.support) : T p.1 = p.2 :=
        dist_eq_zero.mp (by simpa using (onSupport _ (hT p.1) p hp).symm)
      have surj : Function.Surjective T := by
        intro y
        obtain ⟨p,hp,rfl⟩ := covB y
        exact ⟨_,eqT p hp⟩
      have hmT : (latentLaw P fa).map T = latentLaw P fb := by
        rw [← hc.1, Measure.map_map hi.continuous.measurable measurable_fst, ← hc.2]
        exact Measure.map_congr ((show ∀ᵐ p ∂η, p ∈ η.support from η.support_mem_ae).mono eqT)
      have hgT : η = inducedCoupling (latentLaw P fa) T := by
        unfold inducedCoupling
        rw [← hc.1, Measure.map_map (show Measurable (fun x => (x,T x)) from measurable_id.prodMk hi.continuous.measurable) measurable_fst]
        calc
          η = η.map id := Measure.map_id.symm
          _ = η.map ((fun x => (x,T x)) ∘ Prod.fst) := by
            apply Measure.map_congr
            filter_upwards [η.support_mem_ae] with p hp
            exact Prod.ext rfl (eqT p hp).symm
      exact ⟨T, ⟨⟨hi.injective, surj⟩, hi, hmT⟩, hgT⟩
    exact supportP
  exact @result
include Za Zb in
theorem riskBound :
    let loss (T : C(Za,Zb)) : C(Za × Zb,ℝ) := ⟨fun p => dist (T p.1) p.2 ^ 2, by fun_prop⟩
    let risk (μ : Measure (Za × Zb)) (T : C(Za,Zb)) := ∫ p, loss T p ∂μ
    ∀ (μ : Measure (Za × Zb)) [IsProbabilityMeasure μ] (T U : C(Za,Zb)), dist (risk μ T) (risk μ U) ≤ dist (loss T) (loss U) := by
  classical
  intro loss risk
  have result (μ : Measure (Za × Zb)) [IsProbabilityMeasure μ] (T U : C(Za,Zb)) :
    dist (risk μ T) (risk μ U) ≤ dist (loss T) (loss U) := by
    have h (S : C(Za,Zb)) : Integrable (⇑(loss S)) μ :=
      (BoundedContinuousFunction.mkOfCompact (loss S)).integrable μ
    dsimp only [risk]
    rw [Real.dist_eq, ← integral_sub (h T) (h U)]
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun x => loss T x - loss U x)
      (ae_of_all _ fun x => ContinuousMap.dist_apply_le_dist (f := loss T) (g := loss U) x)
  exact @result
include M Za Zb P fa fb A he in
theorem fitUnique :
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ (aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb)),
    ∀ (supportP : P.support = univ),
    ∀ (T : C(Za,Zb)) (hz : fitCost aligned.toMeasure T = 0), T = A := by
  classical
  intro G mG pp diag coords hcoords aligned aligned_eq supportP
  have result (T : C(Za,Zb)) (hz : fitCost aligned.toMeasure T = 0) : T = A := by
    rw [aligned_eq, ← he] at hz
    unfold fitCost inducedCoupling at hz
    rw [lintegral_map (f := fun p : Za × Zb => ENNReal.ofReal (dist (T p.1) p.2 ^ 2))
      (g := fun x : Za => (x,A x)) (by fun_prop) (by fun_prop)] at hz
    have hzero := (lintegral_eq_zero_iff (show Measurable (fun x : Za =>
      ENNReal.ofReal (dist (T x) (A x)^2)) by fun_prop)).mp hz
    have hae : ∀ᵐ x ∂latentLaw P fa, T x = A x := by
      filter_upwards [hzero] with x hx
      exact dist_eq_zero.mp (by simpa only [Pi.zero_apply, ENNReal.ofReal_eq_zero, sq_nonpos_iff] using hx)
    have hclosed := isClosed_eq T.continuous A.continuous
    have hall := (ae_map_iff fa.symm.continuous.measurable.aemeasurable hclosed.measurableSet).mp hae
    have hs := P.support_subset_of_isClosed (hclosed.preimage fa.symm.continuous) hall
    ext x
    simpa using hs (show fa x ∈ P.support by rw [supportP]; trivial)
  exact @result
include M Za Zb P fa fb 𝒯 h𝒯 A hA he in
theorem fitConsistency :
    ∀ (hfit : fitCost (inducedCoupling (latentLaw P fa) (alignMap fa fb)) A = 0),
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ (aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb)),
    let loss (T : C(Za,Zb)) : C(Za × Zb,ℝ) := ⟨fun p => dist (T p.1) p.2 ^ 2, by fun_prop⟩
    ∀ (lossCont : Continuous loss),
    let risk (μ : Measure (Za × Zb)) (T : C(Za,Zb)) := ∫ p, loss T p ∂μ
    ∀ (riskEq : ∀ (μ : Measure (Za × Zb)) [IsFiniteMeasure μ] (T : C(Za,Zb)), ENNReal.ofReal (risk μ T) = fitCost μ T),
    ∀ (riskBound : ∀ (μ : Measure (Za × Zb)) [IsProbabilityMeasure μ] (T U : C(Za,Zb)), dist (risk μ T) (risk μ U) ≤ dist (loss T) (loss U)),
    ∀ (fitUnique : ∀ (T : C(Za,Zb)) (hz : fitCost aligned.toMeasure T = 0), T = A),
    ∀ (η : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za,Zb))
    (hp : ∀ n, 1 ≤ n → IsProbabilityMeasure (η n)) (hw : WeakTendsto η aligned.toMeasure)
    (hm : ∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (η n) (Ts n)), TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop := by
  classical
  intro hfit G mG pp diag coords hcoords aligned aligned_eq loss lossCont risk riskEq riskBound fitUnique
  have result (η : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za,Zb))
    (hp : ∀ n, 1 ≤ n → IsProbabilityMeasure (η n)) (hw : WeakTendsto η aligned.toMeasure)
    (hm : ∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (η n) (Ts n)) :
    TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop := by
    rw [← he, ← ContinuousMap.tendsto_iff_tendstoUniformly]
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨T,_,ms,hms,hT⟩ := h𝒯.tendsto_subseq' (x := Ts ∘ ns)
      ((hns.eventually (eventually_ge_atTop 1)).mono fun n hn => (hm _ hn).1).frequently
    let idx := ns ∘ ms
    have hi : Tendsto idx atTop atTop := hns.comp hms.tendsto_atTop
    have hθ : Tendsto (fun n => loss (Ts (idx n))) atTop (𝓝 (loss T)) :=
      lossCont.continuousAt.tendsto.comp hT
    have hmov : Tendsto (fun n => risk (η (idx n)) (Ts (idx n))) atTop (𝓝 (risk aligned.toMeasure T)) := by
      have hfixed := (hw (BoundedContinuousFunction.mkOfCompact (loss T))).comp hi
      apply (show Tendsto (fun n => risk (η (idx n)) T) atTop (𝓝 (risk aligned.toMeasure T)) from hfixed).congr_dist
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp hθ)
      filter_upwards [hi.eventually (eventually_ge_atTop 1)] with n hn
      letI := hp _ hn
      rw [dist_comm]
      exact riskBound _ _ _
    have hcost := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmov
    have hbase := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hw (BoundedContinuousFunction.mkOfCompact (loss A))).comp hi)
    have hle : ENNReal.ofReal (risk aligned.toMeasure T) ≤ ENNReal.ofReal (risk aligned.toMeasure A) := by
      apply le_of_tendsto_of_tendsto hcost hbase
      filter_upwards [hi.eventually (eventually_ge_atTop 1)] with n hn
      letI := hp _ hn
      exact (riskEq _ _).le.trans (((hm _ hn).2 _ hA).trans (riskEq _ _).ge)
    rw [riskEq, riskEq, aligned_eq, hfit] at hle
    have eqT := fitUnique T (aligned_eq.symm ▸ le_antisymm hle bot_le)
    exact ⟨ms,eqT ▸ hT⟩
  exact @result
include Za Zb in
theorem evCont :
    let evI (z : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ)) := ∫ x, z.2 x ∂z.1
    Continuous evI := by
  classical
  intro evI
  exact by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨μ,g⟩
    have fixed := ((ProbabilityMeasure.continuous_integral_continuousMap g).comp
      (show Continuous (Prod.fst : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ) → _) from continuous_fst)).continuousAt (x := (μ,g))
    apply fixed.tendsto.congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ 
      (tendsto_iff_dist_tendsto_zero.mp (continuous_snd.continuousAt (x := (μ,g))).tendsto)
    apply Eventually.of_forall
    rintro ⟨ν,h⟩
    change dist (∫ x, g x ∂ν) (∫ x, h x ∂ν) ≤ dist h g
    have intg (k : C(Za × Zb,ℝ)) : Integrable (⇑k) ν.toMeasure := (BoundedContinuousFunction.mkOfCompact k).integrable _
    rw [dist_comm,Real.dist_eq, ← integral_sub (intg h) (intg g)]
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
      (f := fun x => h x - g x) (ae_of_all _ fun x => ContinuousMap.dist_apply_le_dist (f := h) (g := g) x)
include Za Zb in
theorem dLaw :
    let evI (z : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ)) := ∫ x, z.2 x ∂z.1
    let kernel (f : BoundedContinuousFunction ℝ ℝ) (p : Za × Zb) : C(Za × Zb,ℝ) :=
  ⟨fun q => f (dist p.1 q.1) - f (dist p.2 q.2), by fun_prop⟩
    let D (f : BoundedContinuousFunction ℝ ℝ) (z : ProbabilityMeasure (Za × Zb) × (Za × Zb)) :=
  evI (z.1,kernel f z.2)
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb))
    (α : Measure Za) (β : Measure Zb) (hc : q.toMeasure ∈ couplings α β) (p : Za × Zb), D f (q,p) = (∫ x, f x ∂distLaw α p.1) - ∫ x, f x ∂distLaw β p.2 := by
  classical
  intro evI kernel D
  have result (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb))
    (α : Measure Za) (β : Measure Zb) (hc : q.toMeasure ∈ couplings α β) (p : Za × Zb) :
    D f (q,p) = (∫ x, f x ∂distLaw α p.1) - ∫ x, f x ∂distLaw β p.2 := by
    let a := f.compContinuous (⟨fun z : Za × Zb => dist p.1 z.1, by fun_prop⟩)
    let b := f.compContinuous (⟨fun z : Za × Zb => dist p.2 z.2, by fun_prop⟩)
    change (∫ z, a z - b z ∂q) = _
    rw [integral_sub (a.integrable _) (b.integrable _)]
    unfold distLaw
    rw [← hc.1, ← hc.2, Measure.map_map (show Measurable (dist p.1) from measurable_const.dist measurable_id) measurable_fst,
      Measure.map_map (show Measurable (dist p.2) from measurable_const.dist measurable_id) measurable_snd,
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable,
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    rfl
  exact @result
include Za Zb in
theorem energyLe :
    let evI (z : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ)) := ∫ x, z.2 x ∂z.1
    let kernel (f : BoundedContinuousFunction ℝ ℝ) (p : Za × Zb) : C(Za × Zb,ℝ) :=
  ⟨fun q => f (dist p.1 q.1) - f (dist p.2 q.2), by fun_prop⟩
    let D (f : BoundedContinuousFunction ℝ ℝ) (z : ProbabilityMeasure (Za × Zb) × (Za × Zb)) :=
  evI (z.1,kernel f z.2)
    ∀ (dCont : ∀ (f : BoundedContinuousFunction ℝ ℝ), Continuous (D f)),
    let score (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) : C(Za × Zb,ℝ) :=
  ⟨fun p => D f (μ,p)^2, ((dCont f).comp (continuous_const.prodMk continuous_id)).pow 2⟩
    let energy (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) :=
  ENNReal.ofReal (evI (μ,score f μ))
    ∀ (dLaw : ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb))
    (α : Measure Za) (β : Measure Zb) (hc : q.toMeasure ∈ couplings α β) (p : Za × Zb), D f (q,p) = (∫ x, f x ∂distLaw α p.1) - ∫ x, f x ∂distLaw β p.2),
    ∀ (energyEq : ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb)), energy f q = ∫⁻ p, ENNReal.ofReal (D f (q,p)^2) ∂q),
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (L : NNReal) (hf : LipschitzWith L f)
    (q : ProbabilityMeasure (Za × Zb)) (α : Measure Za) (β : Measure Zb)
    (hc : q.toMeasure ∈ couplings α β), energy f q ≤ ENNReal.ofReal (((L : ℝ)+1)^2) * lddLP α β q.toMeasure := by
  classical
  intro evI kernel D dCont score energy dLaw energyEq
  have result (f : BoundedContinuousFunction ℝ ℝ) (L : NNReal) (hf : LipschitzWith L f)
    (q : ProbabilityMeasure (Za × Zb)) (α : Measure Za) (β : Measure Zb)
    (hc : q.toMeasure ∈ couplings α β) :
    energy f q ≤ ENNReal.ofReal (((L : ℝ)+1)^2) * lddLP α β q.toMeasure := by
    haveI : IsProbabilityMeasure α := hc.1 ▸ Measure.isProbabilityMeasure_map (μ := q.toMeasure) measurable_fst.aemeasurable
    haveI : IsProbabilityMeasure β := hc.2 ▸ Measure.isProbabilityMeasure_map (μ := q.toMeasure) measurable_snd.aemeasurable
    rw [energyEq,lddLP,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    haveI : IsProbabilityMeasure (distLaw α p.1) := Measure.isProbabilityMeasure_map (f := dist p.1) (measurable_const.dist measurable_id).aemeasurable
    haveI : IsProbabilityMeasure (distLaw β p.2) := Measure.isProbabilityMeasure_map (f := dist p.2) (measurable_const.dist measurable_id).aemeasurable
    change ENNReal.ofReal (D f (q,p)^2) ≤ ENNReal.ofReal (((L:ℝ)+1)^2) * lddCost α β p.1 p.2
    rw [dLaw f q α β hc p]
    exact (AetherConsistency.realGap) _ _ f L hf
  exact @result
include M Za Zb P fa fb he in
theorem energyIdent :
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ (aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb)),
    ∀ (H : Isometry (⇑fa) ∧ Isometry (⇑fb)),
    ∀ (ma : (latentLaw P fa).map fa = P),
    ∀ (alignMM : IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb)),
    let pa : ProbabilityMeasure Za := ⟨latentLaw P fa,
  Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable⟩
    let pb : ProbabilityMeasure Zb := ⟨latentLaw P fb,
  Measure.isProbabilityMeasure_map fb.symm.continuous.measurable.aemeasurable⟩
    let evI (z : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ)) := ∫ x, z.2 x ∂z.1
    let kernel (f : BoundedContinuousFunction ℝ ℝ) (p : Za × Zb) : C(Za × Zb,ℝ) :=
  ⟨fun q => f (dist p.1 q.1) - f (dist p.2 q.2), by fun_prop⟩
    let D (f : BoundedContinuousFunction ℝ ℝ) (z : ProbabilityMeasure (Za × Zb) × (Za × Zb)) :=
  evI (z.1,kernel f z.2)
    ∀ (dCont : ∀ (f : BoundedContinuousFunction ℝ ℝ), Continuous (D f)),
    let score (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) : C(Za × Zb,ℝ) :=
  ⟨fun p => D f (μ,p)^2, ((dCont f).comp (continuous_const.prodMk continuous_id)).pow 2⟩
    let energy (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) :=
  ENNReal.ofReal (evI (μ,score f μ))
    ∀ (dLaw : ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb))
    (α : Measure Za) (β : Measure Zb) (hc : q.toMeasure ∈ couplings α β) (p : Za × Zb), D f (q,p) = (∫ x, f x ∂distLaw α p.1) - ∫ x, f x ∂distLaw β p.2),
    ∀ (energyEq : ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb)), energy f q = ∫⁻ p, ENNReal.ofReal (D f (q,p)^2) ∂q),
    ∀ (q : ProbabilityMeasure (Za × Zb))
    (hc : q.toMeasure ∈ couplings pa.toMeasure pb.toMeasure) (hC2 : DistinguishablePoints P)
    (zero : ∀ f : BoundedContinuousFunction ℝ ℝ, ∀ L : NNReal, LipschitzWith L f → energy f q = 0), q = aligned := by
  classical
  intro G mG pp diag coords hcoords aligned aligned_eq H ma alignMM pa pb evI kernel D dCont score energy dLaw energyEq
  have result (q : ProbabilityMeasure (Za × Zb))
    (hc : q.toMeasure ∈ couplings pa.toMeasure pb.toMeasure) (hC2 : DistinguishablePoints P)
    (zero : ∀ f : BoundedContinuousFunction ℝ ℝ, ∀ L : NNReal, LipschitzWith L f → energy f q = 0) :
    q = aligned := by
    have atSupport (f : BoundedContinuousFunction ℝ ℝ) (L : NNReal) (hf : LipschitzWith L f) :
        ∀ p ∈ q.toMeasure.support, D f (q,p) = 0 := by
      have hz := zero f L hf
      rw [energyEq] at hz
      have hfun : Continuous (fun p => D f (q,p)) := (dCont f).comp (continuous_const.prodMk continuous_id)
      have hh := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.comp (hfun.pow 2)).measurable).mp hz
      apply q.toMeasure.support_subset_of_isClosed (isClosed_eq hfun continuous_const)
      filter_upwards [hh] with p hp
      change ENNReal.ofReal (D f (q,p)^2) = 0 at hp
      simpa only [ENNReal.ofReal_eq_zero, sq_nonpos_iff] using hp
    have laws (p : Za × Zb) (hp : p ∈ q.toMeasure.support) :
        distLaw pa.toMeasure p.1 = distLaw pb.toMeasure p.2 := by
      let a : ProbabilityMeasure ℝ := pa.map (f := dist p.1) (measurable_const.dist measurable_id).aemeasurable
      let b : ProbabilityMeasure ℝ := pb.map (f := dist p.2) (measurable_const.dist measurable_id).aemeasurable
      have h : Tendsto (fun _ : ℕ => a) atTop (𝓝 b) := by
        apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
        rintro f hbd ⟨L,hL⟩
        let g : BoundedContinuousFunction ℝ ℝ := ⟨⟨f,hL.continuous⟩,hbd⟩
        have h := atSupport g L hL p hp
        rw [dLaw g q _ _ hc p] at h
        exact (sub_eq_zero.mp h) ▸ tendsto_const_nhds
      exact congrArg ProbabilityMeasure.toMeasure (show a = b from tendsto_nhds_unique tendsto_const_nhds h)
    have lawA (x : Za) : distLaw (latentLaw P fa) x = distLaw P (fa x) := by
      unfold distLaw latentLaw
      rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fa.symm.continuous.measurable]
      congr 1
      funext y
      simpa using (H.1.dist_eq x (fa.symm y)).symm
    have lawB (x : Zb) : distLaw (latentLaw P fb) x = distLaw P (fb x) := by
      unfold distLaw latentLaw
      rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fb.symm.continuous.measurable]
      congr 1
      funext y
      simpa using (H.2.dist_eq x (fb.symm y)).symm
    let a : Za × Zb → M := fun p => fa p.1
    have ha : Measurable a := fa.continuous.measurable.comp measurable_fst
    have hpush : q.toMeasure.map a = P := by
      change q.toMeasure.map (⇑fa ∘ Prod.fst) = P
      rw [← Measure.map_map fa.continuous.measurable measurable_fst,hc.1]
      exact ma
    have hout : ∀ᵐ p ∂q.toMeasure, a p ∉ collisionSet P := by
      apply ae_of_ae_map (μ := q.toMeasure) (p := fun x => x ∉ collisionSet P) ha.aemeasurable
      rw [hpush]
      apply ae_iff.mpr
      simpa only [DistinguishablePoints, not_not, Set.ofPred_mem_eq] using hC2
    have onGraph : ∀ᵐ p ∂q.toMeasure, p.2 = alignMap fa fb p.1 := by
      filter_upwards [q.toMeasure.support_mem_ae,hout] with p hp hn
      have hl := laws p hp
      change distLaw (latentLaw P fa) p.1 = distLaw (latentLaw P fb) p.2 at hl
      rw [lawA,lawB] at hl
      have eqm : fb p.2 = fa p.1 := by
        by_contra hne
        apply hn
        refine ⟨fb p.2,hne,?_⟩
        funext r
        have cdf (x : M) : (distLaw P x).real (Iic r) = ldd P x r := by
          rw [measureReal_def, distLaw, Measure.map_apply (by fun_prop) measurableSet_Iic]
          have he : (fun y : M => dist x y) ⁻¹' Iic r = Metric.closedBall x r := by
            ext y
            simp [Metric.mem_closedBall, dist_comm]
          rw [he] <;> rfl
        exact (cdf _).symm.trans ((congrArg (fun ν : Measure ℝ => ν.real (Iic r)) hl.symm).trans (cdf _))
      exact fb.injective (by simpa [alignMap] using eqm)
    apply Subtype.ext
    change q.toMeasure = aligned.toMeasure
    rw [aligned_eq]
    unfold inducedCoupling
    change q.toMeasure = pa.toMeasure.map _
    rw [← hc.1, Measure.map_map (g := fun x => (x,alignMap fa fb x))
      (measurable_id.prodMk alignMM.2.1.continuous.measurable) measurable_fst]
    conv_lhs => rw [← Measure.map_id (μ := q.toMeasure)]
    exact Measure.map_congr (onGraph.mono fun p hp => Prod.ext rfl hp)
  exact @result
include Za Zb Ω Xa Xb in
theorem empiricalProb :
    let ea (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xa i ξ)
    let eb (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xb i ξ)
    ∀ (ξ : Ω) {n : ℕ} (hn : 1 ≤ n) (η : Measure (Za × Zb))
    (hc : η ∈ couplings (ea ξ n) (eb ξ n)), IsProbabilityMeasure η := by
  classical
  intro ea eb
  have result (ξ : Ω) {n : ℕ} (hn : 1 ≤ n) (η : Measure (Za × Zb))
    (hc : η ∈ couplings (ea ξ n) (eb ξ n)) : IsProbabilityMeasure η := by
    haveI : IsProbabilityMeasure (η.map Prod.fst) := by
      rw [hc.1]
      refine ⟨?_⟩
      simp [ea,empMeasure,Measure.smul_apply,Measure.finsetSum_apply]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (by simp)
    exact Measure.isProbabilityMeasure_of_map Prod.fst
  exact @result
include M Za Zb P fa fb Ω Pr Xa Xb in
theorem solve :
    ∀ (gwCont : Continuous (fun μ : ProbabilityMeasure (Za × Zb) => gwCost (μ : Measure (Za × Zb)))),
    let G : M → M × M := fun x => (x,x)
    ∀ (mG : Measurable G),
    let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
    let diag := pp.map mG.aemeasurable
    let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
    ∀ (hcoords : Continuous coords),
    let aligned := diag.map hcoords.measurable.aemeasurable
    ∀ (aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb)),
    ∀ (recovery : ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (Za × Zb),
    Tendsto q atTop (𝓝 aligned) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (empMeasure (fun i : Fin (n+1) => Xa i ξ))
        (empMeasure (fun j : Fin (n+1) => Xb j ξ))),
    ∀ (graph : ∀ (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T), inducedCoupling μ T ∈ couplings μ ν),
    ∀ (alignMM : IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb)),
    ∀ (aligned_zero : gwCost aligned.toMeasure = 0),
    let pa : ProbabilityMeasure Za := ⟨latentLaw P fa,
  Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable⟩
    let pb : ProbabilityMeasure Zb := ⟨latentLaw P fb,
  Measure.isProbabilityMeasure_map fb.symm.continuous.measurable.aemeasurable⟩
    let ea (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xa i ξ)
    let eb (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xb i ξ)
    ∀ (empiricalProb : ∀ (ξ : Ω) {n : ℕ} (hn : 1 ≤ n) (η : Measure (Za × Zb))
    (hc : η ∈ couplings (ea ξ n) (eb ξ n)), IsProbabilityMeasure η),
    ∀ᵐ ξ ∂Pr, ∀ (η : ℕ → Measure (Za × Zb)) (J : ℕ → Measure (Za × Zb) → ℝ≥0∞),
    (∀ n, 1 ≤ n → IsOptimalCoupling (J n) (ea ξ n) (eb ξ n) (η n)) →
    (∀ n γ, γ ∈ couplings (ea ξ n) (eb ξ n) → J n γ ≤ gwCost γ) →
    (∀ l : ProbabilityMeasure (Za × Zb), l.toMeasure ∈ couplings pa.toMeasure pb.toMeasure →
      (∀ (F : ProbabilityMeasure (Za × Zb) → ℝ≥0∞), Continuous F → ∀ C : ℝ≥0∞, C ≠ ⊤ →
        (∀ n (q : ProbabilityMeasure (Za × Zb)), q.toMeasure ∈ couplings (ea ξ n) (eb ξ n) →
          F q ≤ C * J n q.toMeasure) → F l = 0) → l = aligned) →
    WeakTendsto η aligned.toMeasure := by
  classical
  intro gwCont G mG pp diag coords hcoords aligned aligned_eq recovery graph alignMM aligned_zero pa pb ea eb empiricalProb
  exact by
    filter_upwards [recovery] with ξ hr
    intro η J ho hcmp ident
    obtain ⟨q,hq,hqc⟩ := hr
    have opt (n : ℕ) := ho (n+1) (Nat.le_add_left 1 n)
    let t (n : ℕ) : ProbabilityMeasure (Za × Zb) :=
      ⟨η (n+1),empiricalProb ξ (Nat.le_add_left 1 n) _ (opt n).1⟩
    have hcost : Tendsto (fun n => gwCost (q n).toMeasure) atTop (𝓝 0) :=
      aligned_zero ▸ gwCont.continuousAt.tendsto.comp hq
    have hJ : Tendsto (fun n => J (n+1) (t n).toMeasure) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost (Eventually.of_forall fun _ => bot_le)
      filter_upwards [hqc] with n hn
      exact ((opt n).2 _ hn).trans (hcmp _ _ hn)
    have ha : aligned.toMeasure ∈ couplings pa.toMeasure pb.toMeasure :=
      aligned_eq ▸ graph _ _ _ alignMM
    have ht : Tendsto t atTop (𝓝 aligned) := by
      apply tendsto_of_subseq_tendsto
      intro ns hns
      obtain ⟨l,ms,hms,hl⟩ := CompactSpace.tendsto_subseq (fun n => t (ns n))
      have hφ := hns.comp hms.tendsto_atTop
      have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_fst
      have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_snd
      have hm1 := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq continuous_fst).comp hφ
      have hm2 := (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq continuous_snd).comp hφ
      have eq1 : l.map measurable_fst.aemeasurable = aligned.map measurable_fst.aemeasurable := by
        apply tendsto_nhds_unique h1 (hm1.congr' ?_)
        filter_upwards [hφ.eventually hqc] with n hn
        exact Subtype.ext (hn.1.trans (opt _).1.1.symm)
      have eq2 : l.map measurable_snd.aemeasurable = aligned.map measurable_snd.aemeasurable := by
        apply tendsto_nhds_unique h2 (hm2.congr' ?_)
        filter_upwards [hφ.eventually hqc] with n hn
        exact Subtype.ext (hn.2.trans (opt _).1.2.symm)
      have eqp : l = aligned := by
        refine ident l ⟨(congrArg ProbabilityMeasure.toMeasure eq1).trans ha.1,
          (congrArg ProbabilityMeasure.toMeasure eq2).trans ha.2⟩ ?_
        intro F hF C hC hb
        have hupper := ENNReal.Tendsto.mul (tendsto_const_nhds (x := C))
          (Or.inr ENNReal.zero_ne_top) hJ (Or.inr hC)
        rw [mul_zero] at hupper
        have hzero : Tendsto (fun n => F (t n)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => hb _ _ (opt n).1)
        exact tendsto_nhds_unique (hF.continuousAt.tendsto.comp hl) (hzero.comp hφ)
      exact ⟨ms,eqp ▸ hl⟩
    intro f
    exact (tendsto_add_atTop_iff_nat 1).mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f)
end
end AlignmentStages
end IdentifiableAlignment
end

open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

theorem _root_.solution {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (Xa : ℕ → Ω → Za) (Xb : ℕ → Ω → Zb) (hXam : ∀ i, Measurable (Xa i))
    (hXbm : ∀ j, Measurable (Xb j)) (hXaind : iIndepFun Xa Pr) (hXbind : iIndepFun Xb Pr)
    (hXab : IndepFun (fun ξ i => Xa i ξ) (fun ξ j => Xb j ξ) Pr)
    (hXalaw : ∀ i, Pr.map (Xa i) = latentLaw P fa) (hXblaw : ∀ j, Pr.map (Xb j) = latentLaw P fb)
    (𝒯 : Set C(Za, Zb)) (h𝒯 : IsCompact 𝒯) (hA𝒯 : ∃ T ∈ 𝒯, ⇑T = alignMap fa fb) :
    (SymmetryBreaking P →
      (∀ᵐ ξ ∂Pr, ∀ (ηs : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za, Zb)),
        (∀ n, 1 ≤ n → IsOptimalCoupling gwCost (empMeasure (fun i : Fin n => Xa i ξ)) (empMeasure (fun j : Fin n => Xb j ξ)) (ηs n)) →
        WeakTendsto ηs (inducedCoupling (latentLaw P fa) (alignMap fa fb)) ∧
        ((∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (ηs n) (Ts n)) →
          TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop)) ∧
      ∀ β : ℝ, 0 < β → β < 1 →
      (∀ᵐ ξ ∂Pr, ∀ (ηs : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za, Zb)),
        (∀ n, 1 ≤ n → IsOptimalCoupling (fusedCost β (empMeasure (fun i : Fin n => Xa i ξ)) (empMeasure (fun j : Fin n => Xb j ξ))) (empMeasure (fun i : Fin n => Xa i ξ)) (empMeasure (fun j : Fin n => Xb j ξ)) (ηs n)) →
        WeakTendsto ηs (inducedCoupling (latentLaw P fa) (alignMap fa fb)) ∧
        ((∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (ηs n) (Ts n)) →
          TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop))) ∧
    (DistinguishablePoints P →
      (∀ᵐ ξ ∂Pr, ∀ (ηs : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za, Zb)),
        (∀ n, 1 ≤ n → IsOptimalCoupling (lddLP (empMeasure (fun i : Fin n => Xa i ξ)) (empMeasure (fun j : Fin n => Xb j ξ))) (empMeasure (fun i : Fin n => Xa i ξ)) (empMeasure (fun j : Fin n => Xb j ξ)) (ηs n)) →
        WeakTendsto ηs (inducedCoupling (latentLaw P fa) (alignMap fa fb)) ∧
        ((∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (ηs n) (Ts n)) →
          TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop))) := by
  classical
  letI : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
  letI : CompactSpace Zb := fb.symm.toHomeomorph.compactSpace
  obtain ⟨A, hA, he⟩ := hA𝒯
  have hfit : fitCost (inducedCoupling (latentLaw P fa) (alignMap fa fb)) A = 0 := by
    rw [← he]
    unfold fitCost inducedCoupling
    rw [lintegral_map (f := fun p : Za × Zb => ENNReal.ofReal (dist (A p.1) p.2 ^ 2)) (by fun_prop) (g := fun x : Za => (x, A x)) (by fun_prop)]
    simp
  have lawa (i : ℕ) : Pr.map (⇑fa ∘ Xa i) = P := by
    rw [← Measure.map_map fa.continuous.measurable (hXam i), hXalaw, latentLaw,
      Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have lawb (i : ℕ) : Pr.map (⇑fb ∘ Xb i) = P := by
    rw [← Measure.map_map fb.continuous.measurable (hXbm i), hXblaw, latentLaw,
      Measure.map_map fb.continuous.measurable fb.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have ldd_le_gw : ∀ {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν), lddLP μ ν η ≤ gwCost η := (AlignmentStages.ldd_le_gw (Za := Za) (Zb := Zb) )
  have fused_le_gw : ∀ {μ : Measure Za} {ν : Measure Zb} {η : Measure (Za × Zb)}
    (hc : η ∈ couplings μ ν) {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1), fusedCost β μ ν η ≤ gwCost η := (AlignmentStages.fused_le_gw (Za := Za) (Zb := Zb) (@ldd_le_gw))
  have gwCont : Continuous (fun μ : ProbabilityMeasure (Za × Zb) => gwCost (μ : Measure (Za × Zb))) := (AlignmentStages.gwCont (Za := Za) (Zb := Zb) )
  let μa := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fa (Xa i ξ))
  let μb := fun (ξ : Ω) (n : ℕ) => empMeasure (fun i : Fin n => fb (Xb i ξ))
  have cellMass : ∀ (s : Set M) (hs : MeasurableSet s), ∀ᵐ ξ ∂Pr, Tendsto (fun n => (μa ξ n).real s) atTop (𝓝 (P.real s)) ∧
      Tendsto (fun n => (μb ξ n).real s) atTop (𝓝 (P.real s)) := (AlignmentStages.cellMass (M := M) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (hXam := hXam) (hXbm := hXbm) (hXaind := hXaind) (hXbind := hXbind) (@lawa) (@lawb))
  have empProb {n : ℕ} (hn : 1 ≤ n) (z : Fin n → M) : IsProbabilityMeasure (empMeasure z) := ⟨by
    simp [empMeasure, Measure.smul_apply, Measure.finsetSum_apply]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (by simp)⟩
  have recoverAt : ∀ (r : ℝ) (hr : 0 < r), ∀ᵐ ξ ∂Pr, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
      ∃ plan ∈ couplings (μa ξ n) (μb ξ n), plan {p : M × M | r ≤ dist p.1 p.2} < δ := (AlignmentStages.recoverAt (M := M) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (@cellMass) (@empProb))
  have concentrated : ∀ᵐ ξ ∂Pr, ∃ (plan : ℕ → Measure (M × M)) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 < r n) ∧
    (∀ᶠ n in atTop, plan n ∈ couplings (μa ξ n) (μb ξ n) ∧
      plan n {p | r n ≤ dist p.1 p.2} < ENNReal.ofReal (r n)) := (AlignmentStages.concentrated (M := M) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (@recoverAt))
  let G : M → M × M := fun x => (x,x)
  have mG : Measurable G := measurable_id.prodMk measurable_id
  have projectionLP : ∀ (η : Measure (M × M)) (t : ℝ) (ht : 0 < t), levyProkhorovEDist η ((η.map Prod.fst).map G) ≤
      max (ENNReal.ofReal t) (η {p | t ≤ dist p.2 p.1}) := (AlignmentStages.projectionLP (M := M) (fa := fa) (fb := fb) (A := A) (he := he) (@mG))
  let pp : ProbabilityMeasure M := ⟨P,inferInstance⟩
  let diag := pp.map mG.aemeasurable
  have modelRecovery : ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (M × M),
    Tendsto q atTop (𝓝 diag) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (μa ξ (n+1)) (μb ξ (n+1)) := (AlignmentStages.modelRecovery (M := M) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (hXam := hXam) (hXaind := hXaind) (@lawa) (@empProb) (@concentrated) (@mG) (@projectionLP))
  let coords : M × M → Za × Zb := Prod.map (⇑fa.symm) (⇑fb.symm)
  have hcoords : Continuous coords := fa.symm.continuous.prodMap fb.symm.continuous
  let aligned := diag.map hcoords.measurable.aemeasurable
  have aligned_eq : aligned.toMeasure = inducedCoupling (latentLaw P fa) (alignMap fa fb) := (AlignmentStages.aligned_eq (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (@mG) (@hcoords))
  have recovery : ∀ᵐ ξ ∂Pr, ∃ q : ℕ → ProbabilityMeasure (Za × Zb),
    Tendsto q atTop (𝓝 aligned) ∧ ∀ᶠ n in atTop,
      (q n).toMeasure ∈ couplings (empMeasure (fun i : Fin (n+1) => Xa i ξ))
        (empMeasure (fun j : Fin (n+1) => Xb j ξ)) := (AlignmentStages.recovery (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (@mG) (@modelRecovery) (@hcoords))
  have graph : ∀ (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T), inducedCoupling μ T ∈ couplings μ ν := (AlignmentStages.graph (Za := Za) (Zb := Zb) )
  have H : Isometry (⇑fa) ∧ Isometry (⇑fb) :=
    ⟨(AetherConsistency.coordIsoA (hfa := hfa)),(AetherConsistency.coordIsoB (hfb := hfb))⟩
  have hia : Isometry (⇑fa.symm) := fun x y => by
    rw [← H.1.edist_eq]; simp
  have hib : Isometry (⇑fb.symm) := fun x y => by
    rw [← H.2.edist_eq]; simp
  have ma : (latentLaw P fa).map fa = P := by
    unfold latentLaw
    rw [Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have mb : (latentLaw P fb).map fb = P := by
    unfold latentLaw
    rw [Measure.map_map fb.continuous.measurable fb.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have conj : ∀ (T : Za → Zb), IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
    ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa := (AlignmentStages.conj (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (@H) (@hia) (@hib) (@ma) (@mb))
  have alignMM : IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb) :=
    (conj _).mpr ⟨id, ⟨Function.bijective_id, isometry_id, Measure.map_id⟩, rfl⟩
  have zero_gw : ∀ (μ : Measure Za) (ν : Measure Zb) (T : Za → Zb) (h : IsMMIso μ ν T), gwCost (inducedCoupling μ T) = 0 := (AlignmentStages.zero_gw (Za := Za) (Zb := Zb) )
  have aligned_zero : gwCost aligned.toMeasure = 0 := aligned_eq ▸ zero_gw _ _ _ alignMM
  have supportP : P.support = univ := (AetherConsistency.fullSupport (hP := hP))
  have popGW : ∀ (η : Measure (Za × Zb)) (hr : SymmetryBreaking P)
    (hc : η ∈ couplings (latentLaw P fa) (latentLaw P fb)) (hη : gwCost η = 0), η = aligned.toMeasure := (AlignmentStages.popGW (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (A := A) (he := he) (@mG) (@hcoords) (@aligned_eq) (@conj) (@supportP))
  let pa : ProbabilityMeasure Za := ⟨latentLaw P fa,
    Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable⟩
  let pb : ProbabilityMeasure Zb := ⟨latentLaw P fb,
    Measure.isProbabilityMeasure_map fb.symm.continuous.measurable.aemeasurable⟩
  let ea (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xa i ξ)
  let eb (ξ : Ω) (n : ℕ) := empMeasure (fun i : Fin n => Xb i ξ)
  let loss (T : C(Za,Zb)) : C(Za × Zb,ℝ) := ⟨fun p => dist (T p.1) p.2 ^ 2, by fun_prop⟩
  have lossCont : Continuous loss := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Za,Zb) × (Za × Zb) => dist (p.1 p.2.1) p.2.2 ^ 2)
    fun_prop
  let risk (μ : Measure (Za × Zb)) (T : C(Za,Zb)) := ∫ p, loss T p ∂μ
  have riskEq (μ : Measure (Za × Zb)) [IsFiniteMeasure μ] (T : C(Za,Zb)) :
      ENNReal.ofReal (risk μ T) = fitCost μ T :=
    ofReal_integral_eq_lintegral_ofReal ((BoundedContinuousFunction.mkOfCompact (loss T)).integrable μ)
      (ae_of_all _ fun p => sq_nonneg _)
  have riskBound : ∀ (μ : Measure (Za × Zb)) [IsProbabilityMeasure μ] (T U : C(Za,Zb)), dist (risk μ T) (risk μ U) ≤ dist (loss T) (loss U) := (AlignmentStages.riskBound (Za := Za) (Zb := Zb) )
  have fitUnique : ∀ (T : C(Za,Zb)) (hz : fitCost aligned.toMeasure T = 0), T = A := (AlignmentStages.fitUnique (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (A := A) (he := he) (@mG) (@hcoords) (@aligned_eq) (@supportP))
  have fitConsistency : ∀ (η : ℕ → Measure (Za × Zb)) (Ts : ℕ → C(Za,Zb))
    (hp : ∀ n, 1 ≤ n → IsProbabilityMeasure (η n)) (hw : WeakTendsto η aligned.toMeasure)
    (hm : ∀ n, 1 ≤ n → IsFitMinimizer 𝒯 (η n) (Ts n)), TendstoUniformly (fun n => ⇑(Ts n)) (alignMap fa fb) atTop := (AlignmentStages.fitConsistency (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (𝒯 := 𝒯) (h𝒯 := h𝒯) (A := A) (hA := hA) (he := he) (@hfit) (@mG) (@hcoords) (@aligned_eq) (@lossCont) (@riskEq) (@riskBound) (@fitUnique))
  let evI (z : ProbabilityMeasure (Za × Zb) × C(Za × Zb,ℝ)) := ∫ x, z.2 x ∂z.1
  have evCont : Continuous evI := (AlignmentStages.evCont (Za := Za) (Zb := Zb) )
  let kernel (f : BoundedContinuousFunction ℝ ℝ) (p : Za × Zb) : C(Za × Zb,ℝ) :=
    ⟨fun q => f (dist p.1 q.1) - f (dist p.2 q.2), by fun_prop⟩
  have kernelCont (f : BoundedContinuousFunction ℝ ℝ) : Continuous (kernel f) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (Za × Zb) × (Za × Zb) => f (dist z.1.1 z.2.1) - f (dist z.1.2 z.2.2))
    fun_prop
  let D (f : BoundedContinuousFunction ℝ ℝ) (z : ProbabilityMeasure (Za × Zb) × (Za × Zb)) :=
    evI (z.1,kernel f z.2)
  have dCont (f : BoundedContinuousFunction ℝ ℝ) : Continuous (D f) :=
    evCont.comp (continuous_fst.prodMk ((kernelCont f).comp continuous_snd))
  let score (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) : C(Za × Zb,ℝ) :=
    ⟨fun p => D f (μ,p)^2, ((dCont f).comp (continuous_const.prodMk continuous_id)).pow 2⟩
  have scoreCont (f : BoundedContinuousFunction ℝ ℝ) : Continuous (score f) :=
    ContinuousMap.continuous_of_continuous_uncurry _ ((dCont f).pow 2)
  let energy (f : BoundedContinuousFunction ℝ ℝ) (μ : ProbabilityMeasure (Za × Zb)) :=
    ENNReal.ofReal (evI (μ,score f μ))
  have energyCont (f : BoundedContinuousFunction ℝ ℝ) : Continuous (energy f) :=
    ENNReal.continuous_ofReal.comp (evCont.comp (continuous_id.prodMk (scoreCont f)))
  have dLaw : ∀ (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb))
    (α : Measure Za) (β : Measure Zb) (hc : q.toMeasure ∈ couplings α β) (p : Za × Zb), D f (q,p) = (∫ x, f x ∂distLaw α p.1) - ∫ x, f x ∂distLaw β p.2 := (AlignmentStages.dLaw (Za := Za) (Zb := Zb) )
  have energyEq (f : BoundedContinuousFunction ℝ ℝ) (q : ProbabilityMeasure (Za × Zb)) :
      energy f q = ∫⁻ p, ENNReal.ofReal (D f (q,p)^2) ∂q := by
    exact ofReal_integral_eq_lintegral_ofReal ((BoundedContinuousFunction.mkOfCompact (score f q)).integrable _)
      (ae_of_all _ fun p => sq_nonneg _)
  have energyLe : ∀ (f : BoundedContinuousFunction ℝ ℝ) (L : NNReal) (hf : LipschitzWith L f)
    (q : ProbabilityMeasure (Za × Zb)) (α : Measure Za) (β : Measure Zb)
    (hc : q.toMeasure ∈ couplings α β), energy f q ≤ ENNReal.ofReal (((L : ℝ)+1)^2) * lddLP α β q.toMeasure := (AlignmentStages.energyLe (Za := Za) (Zb := Zb) (@dCont) (@dLaw) (@energyEq))
  have energyIdent : ∀ (q : ProbabilityMeasure (Za × Zb))
    (hc : q.toMeasure ∈ couplings pa.toMeasure pb.toMeasure) (hC2 : DistinguishablePoints P)
    (zero : ∀ f : BoundedContinuousFunction ℝ ℝ, ∀ L : NNReal, LipschitzWith L f → energy f q = 0), q = aligned := (AlignmentStages.energyIdent (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (A := A) (he := he) (@mG) (@hcoords) (@aligned_eq) (@H) (@ma) (@alignMM) (@dCont) (@dLaw) (@energyEq))
  have empiricalProb : ∀ (ξ : Ω) {n : ℕ} (hn : 1 ≤ n) (η : Measure (Za × Zb))
    (hc : η ∈ couplings (ea ξ n) (eb ξ n)), IsProbabilityMeasure η := (AlignmentStages.empiricalProb (Za := Za) (Zb := Zb) (Ω := Ω) (Xa := Xa) (Xb := Xb) )
  have solve : ∀ᵐ ξ ∂Pr, ∀ (η : ℕ → Measure (Za × Zb)) (J : ℕ → Measure (Za × Zb) → ℝ≥0∞),
    (∀ n, 1 ≤ n → IsOptimalCoupling (J n) (ea ξ n) (eb ξ n) (η n)) →
    (∀ n γ, γ ∈ couplings (ea ξ n) (eb ξ n) → J n γ ≤ gwCost γ) →
    (∀ l : ProbabilityMeasure (Za × Zb), l.toMeasure ∈ couplings pa.toMeasure pb.toMeasure →
      (∀ (F : ProbabilityMeasure (Za × Zb) → ℝ≥0∞), Continuous F → ∀ C : ℝ≥0∞, C ≠ ⊤ →
        (∀ n (q : ProbabilityMeasure (Za × Zb)), q.toMeasure ∈ couplings (ea ξ n) (eb ξ n) →
          F q ≤ C * J n q.toMeasure) → F l = 0) → l = aligned) →
    WeakTendsto η aligned.toMeasure := (AlignmentStages.solve (M := M) (Za := Za) (Zb := Zb) (P := P) (fa := fa) (fb := fb) (Ω := Ω) (Pr := Pr) (Xa := Xa) (Xb := Xb) (@gwCont) (@mG) (@hcoords) (@aligned_eq) (@recovery) (@graph) (@alignMM) (@aligned_zero) (@empiricalProb))
  constructor
  · intro hr
    constructor
    · filter_upwards [solve] with ξ solveξ
      intro η Ts ho
      have hw := solveξ η (fun _ => gwCost) ho (fun _ _ _ => le_rfl) (by
        intro l hl h
        exact Subtype.ext (popGW _ hr hl (h _ gwCont 1 ENNReal.one_ne_top (by simp))))
      exact ⟨aligned_eq ▸ hw,fitConsistency η Ts (fun n hn => empiricalProb ξ hn _ (ho n hn).1) hw⟩
    · intro β hb hb'
      filter_upwards [solve] with ξ solveξ
      intro η Ts ho
      let c := ENNReal.ofReal (1-β)
      have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb')).ne'
      have hw := solveξ η (fun n => fusedCost β (ea ξ n) (eb ξ n)) ho (fun _ _ h => fused_le_gw h hb.le hb'.le) (by
        intro l hl h
        refine Subtype.ext (popGW _ hr hl ?_)
        apply h _ gwCont c⁻¹ (ENNReal.inv_ne_top.mpr hc)
        intro n q _
        have hle : c * gwCost q.toMeasure ≤ fusedCost β (ea ξ n) (eb ξ n) q.toMeasure := le_add_right le_rfl
        simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top,one_mul] using mul_le_mul_right hle c⁻¹)
      exact ⟨aligned_eq ▸ hw,fitConsistency η Ts (fun n hn => empiricalProb ξ hn _ (ho n hn).1) hw⟩
  · intro hC2
    filter_upwards [solve] with ξ solveξ
    intro η Ts ho
    have hw := solveξ η (fun n => lddLP (ea ξ n) (eb ξ n)) ho (fun _ _ h => ldd_le_gw h) (by
      intro l hl h
      refine energyIdent l hl hC2 ?_
      intro f L hf
      exact h _ (energyCont f) _ ENNReal.ofReal_ne_top (fun n q hc => energyLe f L hf q _ _ hc))
    exact ⟨aligned_eq ▸ hw,fitConsistency η Ts (fun n hn => empiricalProb ξ hn _ (ho n hn).1) hw⟩

end IdentifiableAlignment
