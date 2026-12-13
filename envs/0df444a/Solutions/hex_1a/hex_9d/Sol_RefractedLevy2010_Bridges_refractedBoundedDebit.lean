-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedBoundedDebit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:30:23.667761+00:00
-- url     : https://prove2.me/submissions/924fa9a2-1221-4f9e-9cae-65664c3369f9

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∃ C : ℝ → Ω → ℝ, Measurable (Function.uncurry C) ∧
      (∀ t : ℝ, Measurable[𝓕 t.toNNReal] (C t)) ∧
      (∀ ω t s, 0 ≤ t → t ≤ s → 0 ≤ C s ω-C t ω ∧ C s ω-C t ω ≤ δ*(s-t)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → U t.toNNReal ω = x+X.X t.toNNReal ω-C t ω := by
  classical
  let E : Set Ω := {ω | ∀ t : ℝ≥0, U t ω = x+X.X t ω-δ*
    (∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0)}
  have hE : ∀ᵐ ω ∂P, ω ∈ E := hU.2.2
  have hEm : MeasurableSet[𝓕 0] E := (hcomplete Eᶜ (ae_iff.mp hE)).of_compl
  let C (t : ℝ) (ω : Ω) := if ω ∈ E then x+X.X t.toNNReal ω-U t.toNNReal ω else 0
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hJ : Measurable (fun v : ℝ × Ω => (v.1.toNNReal,v.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hCm : Measurable (Function.uncurry C) :=
    ((measurable_const.add (hX.comp hJ)).sub (hU.2.1.1.comp hJ)).ite
      ((𝓕.le 0 E hEm).preimage measurable_snd) measurable_const
  have hCf (t : ℝ) : Measurable[𝓕 t.toNNReal] (C t) :=
    ((measurable_const.add (X.adapted t.toNNReal)).sub (hU.1 t.toNNReal)).ite
      (𝓕.mono zero_le E hEm) measurable_const
  refine ⟨C,hCm,hCf,?_,?_⟩
  · intro ω t s ht hts
    by_cases hω : ω ∈ E
    · let f (u : ℝ) : ℝ := if b < U u.toNNReal ω then 1 else 0
      have hfm : Measurable f := measurable_const.ite (measurableSet_lt measurable_const
        (hU.2.1.1.comp (measurable_real_toNNReal.prodMk measurable_const))) measurable_const
      have hfi (a c : ℝ) : IntervalIntegrable f volume a c := (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
        hfm.aestronglyMeasurable (Eventually.of_forall fun u => by dsimp [f]; split <;> norm_num)
      have hEq (u : ℝ) (hu : 0 ≤ u) : C u ω = δ*(∫ v in (0 : ℝ)..u, f v) := by
        have h := hω u.toNNReal
        change U u.toNNReal ω = x+X.X u.toNNReal ω-δ*(∫ v in (0 : ℝ)..(u.toNNReal : ℝ), f v) at h
        rw [Real.coe_toNNReal _ hu] at h
        rw [show C u ω = _ from if_pos hω,h]
        ring
      rw [hEq t ht,hEq s (ht.trans hts),← mul_sub,
        intervalIntegral.integral_interval_sub_left (hfi 0 s) (hfi 0 t)]
      refine ⟨mul_nonneg hδ (intervalIntegral.integral_nonneg hts (fun v _ => by dsimp [f]; split <;> norm_num)),
        mul_le_mul_of_nonneg_left ?_ hδ⟩
      calc
        (∫ v in t..s, f v) ≤ ∫ _v in t..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hts (hfi _ _) intervalIntegrable_const (fun _ _ => by
            dsimp [f]; split <;> norm_num)
        _ = s-t := by simp
    · simp only [C,if_neg hω,sub_zero,le_refl,true_and]
      exact mul_nonneg hδ (sub_nonneg.mpr hts)
  · filter_upwards [hE] with ω hω
    intro t _
    simp only [C,if_pos hω]
    ring
