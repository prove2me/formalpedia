-- Prove2me | solution 1 for RefractedLevy2010.Bridges.measurableDerivativeDrivenFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:37.012712+00:00
-- url     : https://prove2.me/submissions/08c9f341-b8e7-4a65-ad26-43945f84943e

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_ed.hex_9a.Thm_RefractedLevy2010_Bridges_jointlyMeasurablePicardIteration
import Theorems.hex_86.hex_e6.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardLimit
import Theorems.hex_b1.hex_c7.Thm_RefractedLevy2010_Bridges_orderedRamp
import Theorems.hex_b7.hex_2d.Thm_RefractedLevy2010_Bridges_monotoneFeedbackLimit

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x d : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (hD : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => X.X t.toNNReal ω) d t) :
    ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x+X.X t ω -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0)) := by
  classical
  let F : ℝ → Ω → ℝ := fun t ω => x + X.X t.toNNReal ω
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hF : Measurable (Function.uncurry F) :=
    measurable_const.add (hX.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨r,hr,hrX,hrN,hrBounds,hrLip,hrLim⟩ := RefractedLevy2010.Bridges.orderedRamp b
  have H (n : ℕ) := RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration F hF (r n) (hr n).measurable δ
  choose C hCm hC0 hC using H
  have L (n : ℕ) (ω : Ω) :=
    RefractedLevy2010.Bridges.boundedFeedbackPicardLimit (fun s => F s ω)
      (hF.comp (measurable_id.prodMk measurable_const)) (r n) (hr n) δ ((n : ℝ)+1)
      hδ (by positivity) (fun z => by rw [abs_of_nonneg (hrBounds n z).1]; exact (hrBounds n z).2)
      (hrLip n) (fun k s => C n k s ω) (fun s => hC0 n s ω) (fun k s => hC n k s ω)
  choose c hcm hct hceq using L
  let C' (n : ℕ) (t : ℝ) (ω : Ω) : ℝ := if 0 ≤ t then c n ω t else 0
  have hC' (n : ℕ) : Measurable (Function.uncurry (C' n)) := by
    let A (k : ℕ) (z : ℝ × Ω) := if 0 ≤ z.1 then C n k z.1 z.2 else 0
    refine measurable_of_tendsto_metrizable (f := A)
      (fun k => (hCm n k).ite (measurableSet_le measurable_const measurable_fst) measurable_const)
      (tendsto_pi_nhds.mpr fun z => ?_)
    by_cases hz : 0 ≤ z.1
    · simpa only [A, Function.uncurry, C', if_pos hz] using hct n z.2 z.1 hz
    · simpa [A,C',Function.uncurry,hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  let V (n : ℕ) (t : ℝ) (ω : Ω) := F t ω - C' n t ω
  have hVm (n : ℕ) : Measurable (Function.uncurry (V n)) := hF.sub (hC' n)
  have heq (ω : Ω) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      V n t ω = F t ω - δ * ∫ s in (0 : ℝ)..t, r n (V n s ω) := by
    have he : (∫ s in (0 : ℝ)..t, r n (V n s ω)) =
        ∫ s in (0 : ℝ)..t, r n (F s ω-c n ω s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      simp [V,C',hs.1]
    rw [he]
    simp only [V,C',if_pos ht,hceq n ω t ht]
  let A₀ : Set Ω := {ω | ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt (fun t => X.X t.toNNReal ω) d t}
  obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null
    (show P A₀ᶜ = 0 from ae_iff.mp hD)
  let A := Bᶜ
  have hAm : MeasurableSet A := hBm.compl
  have hAae : ∀ᵐ ω ∂P, ω ∈ A := ae_iff.mpr (by simpa [A] using hB0)
  have hAg : A ⊆ A₀ := by
    intro ω hω
    by_contra! H
    exact hω (hB H)
  let U : ℝ≥0 → Ω → ℝ := fun t ω =>
    if ω ∈ A then liminf (fun n => V n (t : ℝ) ω) atTop else 0
  have hUm : Measurable (Function.uncurry U) :=
    (Measurable.liminf fun n => (hVm n).comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)).ite
      (hAm.preimage measurable_snd) measurable_const
  have hEq (ω : Ω) (hω : ω ∈ A) (t : ℝ≥0) :
      U t ω = x + X.X t ω - δ * ∫ s in (0 : ℝ)..(t : ℝ),
        if b < U s.toNNReal ω then (1 : ℝ) else 0 := by
    have hω' : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
        HasDerivAt (fun s => X.X s.toNNReal ω) d s := hAg hω
    have hF' : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt (fun s => F s ω) d s :=
      hω'.mono fun s hs => hs.const_add x
    obtain ⟨u,hu,hlim,he⟩ := RefractedLevy2010.Bridges.monotoneFeedbackLimit
      (fun t => F t ω) δ d b hδ hd hF' (fun n t => V n t ω) r
      (fun n => (hVm n).comp (measurable_id.prodMk measurable_const))
      (fun n => (hr n).measurable) hrX hrN hrBounds hrLim (heq ω)
    have hUeq (s : ℝ≥0) : U s ω = u (s : ℝ) := by
      simpa only [U,if_pos hω] using (hlim _ s.coe_nonneg).liminf_eq
    rw [hUeq t,he _ t.coe_nonneg]
    simp only [F,Real.toNNReal_coe]
    congr 1
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    change (if b < u s then (1 : ℝ) else 0) = (if b < U s.toNNReal ω then 1 else 0)
    rw [hUeq s.toNNReal,Real.coe_toNNReal s hs.1]
  have hCcont (ω : Ω) (hω : ω ∈ A) : Continuous (fun t : ℝ≥0 => U t ω - (x+X.X t ω)) := by
    have hm : Measurable (fun s : ℝ => U s.toNNReal ω) :=
      hUm.comp (measurable_real_toNNReal.prodMk measurable_const)
    have hi : ∀ a z, IntervalIntegrable (fun s : ℝ => if b < U s.toNNReal ω then (1 : ℝ) else 0) volume a z :=
      fun a z => (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        (measurable_const.ite (measurableSet_lt measurable_const hm) measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun s => by by_cases hs : b < U s.toNNReal ω <;> simp [hs])
    have hIdent : (fun t : ℝ≥0 => U t ω-(x+X.X t ω)) = fun t : ℝ≥0 =>
          -δ * ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0 := by
      funext t
      rw [hEq ω hω t]
      ring
    rw [hIdent]
    exact continuous_const.mul ((intervalIntegral.continuous_primitive hi 0).comp continuous_subtype_val)
  have hUreg : Regular U := by
    refine ⟨hUm,fun ω t => ?_, fun ω t ht => ?_⟩
    · by_cases hω : ω ∈ A
      · have hc := (hCcont ω hω).continuousAt.continuousWithinAt.add
          (continuousWithinAt_const.add (X.rightCont ω t) :
             ContinuousWithinAt (fun s => x+X.X s ω) (Ici t) t)
        change ContinuousWithinAt (fun s => U s ω-(x+X.X s ω)+(x+X.X s ω)) (Ici t) t at hc
        simpa only [sub_add_cancel] using hc
      · simpa [U,hω] using
          (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0 => (0 : ℝ)) (Ici t) t)
    · by_cases hω : ω ∈ A
      · obtain ⟨l,hl⟩ := X.leftLim ω t ht
        refine ⟨U t ω-(x+X.X t ω)+(x+l),?_⟩
        simpa only [sub_add_cancel] using
          (((hCcont ω hω).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
            (hl.const_add x))
      · exact ⟨0,by simpa [U,hω] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] t) (𝓝 0))⟩
  have hUeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0 :=
    hAae.mono fun ω hω t => hEq ω hω t
  exact ⟨U,hUreg,hUeq⟩
