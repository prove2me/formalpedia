-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_B_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:41:59.256708+00:00
-- url     : https://prove2.me/submissions/aaa1e863-8511-45d7-b924-d9749d12cae3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fb.hex_02.Thm_ExPostPrivacy_pinned_covariance
import Theorems.hex_87.hex_50.Thm_ExPostPrivacy_gaussian_pinned_segment
import Theorems.hex_86.hex_97.Thm_ExPostPrivacy_vector_brownian_scaling
import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem rerandomize {Ω U V W : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → U) (g : Ω → V) (h : Ω → W)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (h₁ : IndepFun f (fun w => (g w,h w)) μ) (h₂ : IndepFun g h μ) :
    μ.map (fun w => (f w,g w,h w)) =
      (μ.prod μ).map (fun p => (f p.1,g p.1,h p.2)) := by
  have h₃ : IndepFun f g μ := h₁.comp measurable_id measurable_fst
  have h₄ := Measure.map_prod_map μ μ (hf.prodMk hg) hh
  have h₅ := congrArg (fun P => Measure.map MeasurableEquiv.prodAssoc P) h₄
  rw [h₁.map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable,
    h₂.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable,
    ← Measure.prodAssoc_prod, ← h₃.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)] at h₅
  exact h₅

private theorem measB {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (t : ℝ≥0) : Measurable (B t) :=
  hB.2.1.comp (measurable_const.prodMk measurable_id)


theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (T : ℝ≥0) (hT : 0 < T) :
    let X := pinned T A b B
    (∀ (A' : Ω → Vec d) (b' : Vec d), Measurable A' →
      IndepFun A' (fun w => (A w, fun t : Set.Iic T => X t.val w)) μ →
      segmentLaw μ T (fun t w => X t w + interpolate ((t : ℝ)/T) (A' w) b') =
        segmentLaw (μ.prod μ) T (pinned T (fun p => A p.1 + A' p.1) (b+b')
          (fun t p => B t p.2))) ∧
    (Integrable A μ → ∀ t ≤ T, (∫ w, X t w ∂μ) =
      interpolate ((t : ℝ)/T) (∫ w, A w ∂μ) b) ∧
    (MemLp A 2 μ → ∀ s ≤ T, ∀ t ≤ T, ∀ i j, bridgeCov μ X s t i j =
      (1-(s : ℝ)/T)*(1-(t : ℝ)/T) * covariance (fun w => A w i) (fun w => A w j) μ +
      (if i = j then min (s : ℝ) (t : ℝ) - (s : ℝ)*t/T else 0)) ∧
    (∀ C : ℝ≥0, 0 < C →
      segmentLaw μ (C*T) (fun t w => Real.sqrt C • X (t/C) w) =
        segmentLaw μ (C*T) (pinned (C*T) (fun w => Real.sqrt C • A w) (Real.sqrt C • b) B)) ∧
    (HasGaussianLaw A μ → determinedGaussian μ T X) := by
  have hμ := hB.1
  refine ⟨?_,?_,fun h2 s hs t ht i j => pinned_covariance μ B hB A hA h2 b hind T hT s t hs ht i j,
    ?_,fun hg => gaussian_pinned_segment μ B hB A hA hg b hind T hT⟩
  · intro A' b' hA' hi
    let Z := Set.Iic T → Vec d
    let O := fun w (t : Set.Iic T) => B t.val w - ((t.val : ℝ)/T) • B T w
    have ho : Measurable O := by
      have hmeas := measB hB
      unfold O
      fun_prop
    have h₂ : IndepFun A O μ := by
      let G := fun (z : ℝ≥0 → Vec d) (t : Set.Iic T) => z t.val - ((t.val : ℝ)/T) • z T
      have hG : Measurable G := by unfold G; fun_prop
      exact hind.comp measurable_id hG
    have h₁ : IndepFun A' (fun w => (A w,O w)) μ := by
      let G := fun p : Vec d × Z => (p.1,fun t : Set.Iic T =>
        p.2 t - interpolate ((t.val:ℝ)/T) p.1 b)
      have hG : Measurable G := by unfold G interpolate; fun_prop
      convert hi.comp measurable_id hG using 1 <;> try rfl
      funext w
      refine Prod.ext ?_ ?_
      · rfl
      funext t
      simp only [Function.comp_apply,G,pinned,O]
      abel
    let H := fun (p : Vec d × Vec d × Z) (t : Set.Iic T) =>
      interpolate ((t.val:ℝ)/T) (p.2.1 + p.1) (b+b') + p.2.2 t
    have hH : Measurable H := by unfold H interpolate; fun_prop
    have hh := congrArg (fun P => Measure.map H P) (rerandomize μ A' A O hA' hA ho h₁ h₂)
    change (μ.map (fun w => (A' w,A w,O w))).map H =
      ((μ.prod μ).map (fun p => (A' p.1,A p.1,O p.2))).map H at hh
    rw [Measure.map_map hH (by fun_prop), Measure.map_map hH (by fun_prop)] at hh
    unfold segmentLaw
    refine Eq.trans ?_ (Eq.trans hh ?_)
    · congr 1
      funext w t
      simp only [Function.comp_apply,H,pinned,O,interpolate,smul_add]
      abel
    · congr 1
      funext p t
      simp only [Function.comp_apply,H,pinned,O]
      abel
  · intro ha t _
    have hi (s : ℝ≥0) (i : Fin d) : Integrable (fun w => B s w i) μ :=
      (hB.2.2.1 i).integrable_eval s
    have hbi (s : ℝ≥0) : Integrable (B s) μ := Integrable.of_eval (hi s)
    have hzero (s : ℝ≥0) : (∫ w, B s w ∂μ) = 0 := by
      funext i
      rw [eval_integral (f := B s) (hi s)]
      exact (hB.2.2.1 i).integral_eval s
    have hl := ha.smul ((1:ℝ)-(t:ℝ)/T)
    have hr : Integrable (fun _ : Ω => ((t:ℝ)/T) • b) μ := integrable_const _
    unfold pinned interpolate
    have hl' : Integrable (fun w => ((1:ℝ)-(t:ℝ)/T) • A w) μ := hl
    have hi' : Integrable (fun w => ((t:ℝ)/T) • B T w) μ := (hbi T).smul ((t:ℝ)/T)
    have hm : Integrable (fun w => ((1:ℝ)-(t:ℝ)/T) • A w + ((t:ℝ)/T) • b) μ := hl'.add hr
    have hq : Integrable (fun w => ((1:ℝ)-(t:ℝ)/T) • A w + ((t:ℝ)/T) • b + B t w) μ :=
      hm.add (hbi t)
    rw [integral_sub hq hi',
      integral_add hm (hbi t),integral_add hl' hr,integral_smul,integral_const,
      integral_smul,hzero,hzero]
    simp
  · intro C hC
    let W := fun w t => B t w
    let V := fun w (t : ℝ≥0) => Real.sqrt C • B (t / C) w
    let g := fun (z : ℝ≥0 → Vec d) (t : ℝ≥0) => Real.sqrt C • z (t/C)
    have hg : Measurable g := by unfold g; fun_prop
    have hw : Measurable W := measurable_pi_lambda _ (measB hB)
    have hv : Measurable V := hg.comp hw
    have hi : IndepFun A V μ := hind.comp measurable_id hg
    have he : μ.map (fun w => (A w,V w)) = μ.map (fun w => (A w,W w)) := by
      rw [hi.map_prod_eq_prod_map_map hA.aemeasurable hv.aemeasurable,
        hind.map_prod_eq_prod_map_map hA.aemeasurable hw.aemeasurable]
      exact congrArg (fun P => (μ.map A).prod P) (vector_brownian_scaling μ B hB C hC)
    let H := fun (p : Vec d × (ℝ≥0 → Vec d)) (t : Set.Iic (C*T)) =>
      interpolate ((t.val:ℝ)/(C*T)) (Real.sqrt C • p.1) (Real.sqrt C • b) +
        p.2 t.val - ((t.val:ℝ)/(C*T)) • p.2 (C*T)
    have hH : Measurable H := by unfold H interpolate; fun_prop
    have h := congrArg (fun P => Measure.map H P) he
    change (μ.map (fun w => (A w,V w))).map H = (μ.map (fun w => (A w,W w))).map H at h
    rw [Measure.map_map hH (hA.prodMk hv),Measure.map_map hH (hA.prodMk hw)] at h
    unfold segmentLaw
    refine Eq.trans ?_ h
    congr 1
    funext w t
    simp only [Function.comp_apply,H,pinned,V,NNReal.coe_div,
      mul_div_cancel_left₀ _ hC.ne',div_mul_eq_div_div,interpolate,
      smul_sub,smul_add]
    simp only [smul_smul]
    ring_nf
