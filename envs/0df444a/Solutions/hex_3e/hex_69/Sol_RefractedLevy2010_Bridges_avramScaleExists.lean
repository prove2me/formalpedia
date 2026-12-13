-- Prove2me | solution 1 for RefractedLevy2010.Bridges.avramScaleExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:31:13.734838+00:00
-- url     : https://prove2.me/submissions/8e3be765-fc71-4a20-8e19-555e5366c9b3

import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_a5.hex_7a.Thm_RefractedLevy2010_Bridges_canonicalPathRecord
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set ProbabilityTheory
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology

private theorem nonAntitone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0 ≤ θ) (hp : 0 < X.ψ θ) :
    ¬ ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 => X.X t ω) := by
  letI := X.isProbability
  intro h
  have hbound : ∀ᵐ ω ∂P, Real.exp (θ*X.X 1 ω) ≤ 1 := by
    filter_upwards [h] with ω hω
    have hh : X.X 1 ω ≤ X.X 0 ω := hω (show (0 : ℝ≥0) ≤ 1 by positivity)
    rw [X.X_zero ω] at hh
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hh)
  have H := X.laplace 1 θ hθ
  have hm := integral_mono_ae H.1 (integrable_const (1 : ℝ)) hbound
  rw [H.2] at hm
  have hm' : Real.exp (X.ψ θ) ≤ 1 := by simpa [SpectrallyNegativeLevy.ψ] using hm
  exact (not_le_of_gt hp) (Real.exp_le_one_iff.mp hm')

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ q : ℝ) (hθ : 0 ≤ θ) (hp : 0 < X.ψ θ) (hq : 0 ≤ q) :
    ∃ W : ℝ → ℝ, IsScaleFunction X q W := by
  obtain ⟨S,mS,Q,𝓖,Y,hY⟩ := RefractedLevy2010.Bridges.canonicalPathRecord X
  letI : MeasurableSpace S := mS
  letI := Y.isProbability
  have hn := nonAntitone Y θ hθ (by rwa [hY])
  obtain ⟨D,hD,hLap⟩ := chapter_eight_source_model_of_avram Q 𝓖 Y
    (avram_source_is_levy_process Q 𝓖 Y)
    (rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (𝓖.le t) le_rfl) Y.rightCont)
    hn Y.ψ (fun _ _ => rfl)
  obtain ⟨W,hW,_⟩ := source_result81_scale_exists_positive S Q D Y.ψ hLap
  have hDom := (source_result81_levy_root_domain Y hn).2 q hq
  have H := hW q hq
  refine ⟨W q, H.2.1, fun y _ => H.2.2.1 y, H.2.2.2.1, H.2.2.2.2.1, ?_⟩
  intro β hβ hqβ
  have hqβ' : q < Y.ψ β := by simpa only [hY] using hqβ
  have HH := H.2.2.2.2.2 β hβ ((hDom.2 β hβ).mpr hqβ')
  simpa only [hY,neg_mul] using HH
