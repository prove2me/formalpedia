-- Prove2me | solution 1 for RefractedLevy2010.Bridges.smoothFeedbackAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:20:21.786941+00:00
-- url     : https://prove2.me/submissions/f083c5fc-d0c6-4e08-9d54-d942847ee40d

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_86.hex_e6.Thm_RefractedLevy2010_Bridges_boundedFeedbackPicardLimit
import Theorems.hex_ed.hex_9a.Thm_RefractedLevy2010_Bridges_jointlyMeasurablePicardIteration
import Theorems.hex_e3.hex_47.Thm_RefractedLevy2010_Bridges_monotoneSmoothFeedbackApproximation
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
    (δ x : ℝ) (hδ : 0 ≤ δ)
    (r : ℝ → ℝ) (hr : Continuous r) (hrM : Monotone r)
    (hrB : ∀ z, 0 ≤ r z ∧ r z ≤ 1) (K : ℝ) (hK : 0 ≤ K)
    (hrL : ∀ y z, |r y-r z| ≤ K*|y-z|)
    (U : ℝ → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (heq : ∀ ω t, 0 ≤ t → U t ω = x + X.X t.toNNReal ω -
      δ * ∫ s in (0 : ℝ)..t, r (U s ω)) :
    ∀ T : ℝ≥0, Measurable[𝓕 T] (U (T : ℝ)) := by
  intro T
  have hX := cappedDriver X T x
  let F : ℝ → Ω → ℝ := fun s ω => x + X.X (min s.toNNReal T) ω
  have hDriver (ω : Ω) (s : ℝ) (hs : s.toNNReal ≤ T) :
      F s ω = x + X.X s.toNNReal ω := by simp [F,min_eq_left hs]
  have hUp (ω : Ω) : Measurable (fun s : ℝ => U s ω) :=
    hU.comp (measurable_id.prodMk measurable_const)
  letI : MeasurableSpace Ω := 𝓕 T
  have hF : Measurable (Function.uncurry F) := hX
  obtain ⟨C,hCm,hC0,hC⟩ := RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration F hF
    r hr.measurable δ
  have L (ω : Ω) :=
    RefractedLevy2010.Bridges.boundedFeedbackPicardLimit (fun s => F s ω)
      (hF.comp (measurable_id.prodMk measurable_const)) r hr δ K
      hδ hK (fun z => by rw [abs_of_nonneg (hrB z).1]; exact (hrB z).2)
      hrL (fun k s => C k s ω) (fun s => hC0 s ω) (fun k s => hC k s ω)
  choose c hcm hct hceq using L
  have hCmeas : Measurable (fun ω => c ω (T : ℝ)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun k ω => C k (T : ℝ) ω)
      (fun k => (hCm k).comp (measurable_const.prodMk measurable_id))
    exact tendsto_pi_nhds.mpr fun ω => hct ω (T : ℝ) T.coe_nonneg
  let V : ℝ → Ω → ℝ := fun s ω => F s ω-c ω s
  have hmeas : Measurable (V (T : ℝ)) :=
    (hF.comp (measurable_const.prodMk measurable_id)).sub hCmeas
  have hVeq (ω : Ω) : V (T : ℝ) ω = U (T : ℝ) ω := by
    have H := RefractedLevy2010.Bridges.monotoneSmoothFeedbackApproximation
      (fun s => F s ω) (fun s => U s ω) (hUp ω) δ (T : ℝ) hδ T.coe_nonneg
      r hr.measurable (fun z => (hrB z).1) (fun z => (hrB z).2)
      (fun _ => r) (fun _ => hr.measurable) (fun _ => hrM)
      (fun _ z => (hrB z).1) (fun _ z => (hrB z).2) (fun _ => tendsto_const_nhds)
      (fun _ s => V s ω) (fun _ => (hF.comp (measurable_id.prodMk measurable_const)).sub (hcm ω)) ?_ ?_
    · exact tendsto_nhds_unique tendsto_const_nhds H
    · intro s hs
      have hle : s.toNNReal ≤ T := by
        exact_mod_cast (show (s.toNNReal : ℝ) ≤ (T : ℝ) by simpa [Real.coe_toNNReal s hs.1] using hs.2)
      rw [hDriver ω s hle]
      exact heq ω s hs.1
    · intro n s hs
      dsimp [V]
      rw [hceq ω s hs.1]
  exact (funext hVeq : V (T : ℝ) = U (T : ℝ)) ▸ hmeas
