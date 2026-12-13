-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hasDensityTranslateBack
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:22:05.546428+00:00
-- url     : https://prove2.me/submissions/ff5c4b85-3484-4cc1-8785-6b793743ae95

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : ℝ≥0 → Ω → ℝ) (q : ℝ) (T : Ω → ℝ≥0∞) (c : ℝ)
    (g : ℝ → ℝ) (hg : HasDensity P U' q T g)
    (hShift : ∀ B : Set ℝ, occupation P U' q T B = occupation P U q T ((fun y => y+c) ⁻¹' B)) :
    HasDensity P U q T (fun y => g (y+c)) := by
  let F (z : ℝ) := z+c
  have hf : MeasurePreserving F volume volume := measurePreserving_add_right volume c
  have hfm : MeasurableEmbedding F := (Homeomorph.addRight c).measurableEmbedding
  refine ⟨hg.1.comp hf.measurable,hf.quasiMeasurePreserving.tendsto_ae.eventually hg.2.1,?_⟩
  intro B hB
  let C := (fun z : ℝ => z-c) ⁻¹' B
  have hC : MeasurableSet C := hB.preimage (measurable_id.sub_const c)
  have hF : F ⁻¹' C = B := by
    ext z
    simp [F,C]
  have h := hShift C
  change occupation P U' q T C = occupation P U q T (F ⁻¹' C) at h
  rw [hF,hg.2.2 C hC] at h
  rw [← h,← hF]
  exact (hf.setLIntegral_comp_preimage_emb hfm (fun y => ENNReal.ofReal (g y)) C).symm
