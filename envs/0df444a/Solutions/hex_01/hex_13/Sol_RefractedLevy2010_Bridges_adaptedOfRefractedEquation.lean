-- Prove2me | solution 1 for RefractedLevy2010.Bridges.adaptedOfRefractedEquation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:27:31.406655+00:00
-- url     : https://prove2.me/submissions/a2bd40a4-c3b2-48f1-a3bc-4399271e88ea

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_86.hex_e6.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardLimit
import Theorems.hex_ed.hex_9a.Thm_RefractedLevy2010_Bridges_jointlyMeasurablePicardIteration
import Theorems.hex_e3.hex_47.Thm_RefractedLevy2010_Bridges_monotoneSmoothFeedbackApproximation
import Theorems.hex_f4.hex_0c.Thm_RefractedLevy2010_Bridges_lipschitzRampForStrictThreshold
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology

private theorem cappedDriver {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (x : ℝ) :
    @Measurable (ℝ × Ω) ℝ
      (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) (𝓕 T)) _
      (fun z => x + X.X (min z.1.toNNReal T) z.2) := by
  let F : ℝ≥0 → Ω → ℝ := fun s ω => X.X (min s T) ω
  have hs (s : ℝ≥0) : @Measurable Ω ℝ (𝓕 T) _ (F s) :=
    (X.adapted (min s T)).mono (𝓕.mono (min_le_right _ _)) le_rfl
  have hr (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => F u ω) (Ici s) s := by
    have hmin : Continuous (fun u : ℝ≥0 => min u T) := continuous_id.min continuous_const
    exact (X.rightCont ω (min s T)).comp (f := fun u : ℝ≥0 => min u T) hmin.continuousAt.continuousWithinAt
      (fun u hu => mem_Ici.mpr (min_le_min_right _ (mem_Ici.mp hu)))
  change @Measurable (ℝ × Ω) ℝ (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) (𝓕 T)) _
    (fun z => x + F z.1.toNNReal z.2)
  letI : MeasurableSpace Ω := 𝓕 T
  have hm := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
    F hs hr
  exact measurable_const.add (hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))

open RefractedLevy2010

noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0) :
    Adapted 𝓕 U := by
  classical
  intro T
  let G : Set Ω := {ω | ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0}
  have hz : P Gᶜ = 0 := ae_iff.mp heq
  have hG : MeasurableSet[𝓕 T] G :=
    MeasurableSet.of_compl ((𝓕.mono (zero_le : (0 : ℝ≥0) ≤ T)) _ (hcomplete Gᶜ hz))
  have hUp (ω : Ω) : Measurable (fun s : ℝ => U s.toNNReal ω) :=
    hU.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hX := cappedDriver X T x
  let F : ℝ → Ω → ℝ := fun s ω => x + X.X (min s.toNNReal T) ω
  have hDriver (ω : Ω) (s : ℝ) (hs : s.toNNReal ≤ T) :
      F s ω = x + X.X s.toNNReal ω := by simp [F, min_eq_left hs]
  have hbad (S : Set ℝ) : MeasurableSet[𝓕 T] ((U T) ⁻¹' S ∩ Gᶜ) := by
    have hm : P ((U T) ⁻¹' S ∩ Gᶜ) = 0 := measure_mono_null inter_subset_right hz
    exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ T)) _ (hcomplete _ hm)
  letI : MeasurableSpace Ω := 𝓕 T
  have hF : Measurable (Function.uncurry F) := hX
  let q : ℝ → ℝ := fun z => if b < z then 1 else 0
  have hq : Measurable q :=
    measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hq0 (z : ℝ) : 0 ≤ q z := by by_cases h : b < z <;> simp [q, h]
  have hq1 (z : ℝ) : q z ≤ 1 := by by_cases h : b < z <;> simp [q, h]
  obtain ⟨r,hr,hrM,hrB,hrL,hrT⟩ :=
    RefractedLevy2010.Bridges.lipschitzRampForStrictThreshold b
  have H (n : ℕ) := RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration F hF
    (r n) (hr n).measurable δ
  choose C hCm hC0 hC using H
  have L (n : ℕ) (ω : Ω) :=
    RefractedLevy2010.Bridges.boundedFeedbackPicardLimit (fun s => F s ω)
      (hF.comp (measurable_id.prodMk measurable_const)) (r n) (hr n) δ ((n : ℝ)+1)
      hδ (by positivity) (fun z => by rw [abs_of_nonneg (hrB n z).1]; exact (hrB n z).2)
      (hrL n) (fun k s => C n k s ω) (fun s => hC0 n s ω) (fun k s => hC n k s ω)
  choose c hcm hct hceq using L
  have hCmeas (n : ℕ) : Measurable (fun ω => c n ω (T : ℝ)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun k ω => C n k (T : ℝ) ω)
      (fun k => (hCm n k).comp (measurable_const.prodMk measurable_id))
    exact tendsto_pi_nhds.mpr fun ω => hct n ω (T : ℝ) T.coe_nonneg
  let V : ℕ → ℝ → Ω → ℝ := fun n s ω => F s ω - c n ω s
  have hVm (n : ℕ) : Measurable (fun ω => V n (T : ℝ) ω) :=
    (hF.comp (measurable_const.prodMk measurable_id)).sub (hCmeas n)
  have hT0 (ω : Ω) (hω : ω ∈ G) :
      Tendsto (fun n => V n (T : ℝ) ω) atTop (𝓝 (U T ω)) := by
    have hlim := RefractedLevy2010.Bridges.monotoneSmoothFeedbackApproximation
      (fun s => F s ω) (fun s => U s.toNNReal ω) (hUp ω) δ (T : ℝ) hδ T.coe_nonneg
      q hq hq0 hq1 r (fun n => (hr n).measurable) hrM
      (fun n z => (hrB n z).1) (fun n z => (hrB n z).2) hrT (fun n t => V n t ω)
      (fun n => (hF.comp (measurable_id.prodMk measurable_const)).sub (hcm n ω)) ?_ ?_
    · simpa only [Real.toNNReal_coe] using hlim
    · intro s hs
      have hle : s.toNNReal ≤ T :=
        by exact_mod_cast (show (s.toNNReal : ℝ) ≤ (T : ℝ) by simpa [Real.coe_toNNReal s hs.1] using hs.2)
      rw [hDriver ω s hle]
      simpa [q, Real.coe_toNNReal s hs.1] using hω s.toNNReal
    · intro n s hs
      dsimp [V]
      rw [hceq n ω s hs.1]
  let A : ℕ → Ω → ℝ := fun n ω => if ω ∈ G then V n (T : ℝ) ω else U T ω
  have hAm (n : ℕ) : Measurable (A n) := by
    intro S hS
    have hE : (A n) ⁻¹' S = ((fun ω => V n (T : ℝ) ω) ⁻¹' S ∩ G) ∪ ((U T) ⁻¹' S ∩ Gᶜ) := by
      ext ω
      by_cases hω : ω ∈ G <;> simp [A, hω]
    rw [hE]
    exact ((hVm n hS).inter hG).union (hbad S)
  change Measurable (U T)
  refine measurable_of_tendsto_metrizable hAm (tendsto_pi_nhds.mpr fun ω => ?_)
  by_cases hω : ω ∈ G
  · simpa only [A, if_pos hω] using hT0 ω hω
  · simpa only [A, if_neg hω] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => U T ω) atTop (𝓝 (U T ω)))
