-- Prove2me | solution 1 for LoeffenRenaud2010.lemma31
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:57:02.948485+00:00
-- url     : https://prove2.me/submissions/3d6af593-2ddf-4485-a235-46156bfe1117

import Theorems.hex_f5.hex_71.Thm_LoeffenRenaud2010_Bridges_actual_avram_deficit_integrable_envelope
import Theorems.hex_75.hex_bf.Thm_LoeffenRenaud2010_Bridges_actual_avram_right_continuous_terminal_geometry
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    (∀ x ≥ (0 : ℝ),
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (fun _ _ => 0)) P) ∧
    (∀ b x : ℝ, 0 ≤ x → x ≤ b →
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1
        (barrierStrategy X x b)) P) := by
  obtain ⟨E,hE,hEnv⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope X q hq hmean
  have H (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
      (hD : IsAdmissible X x D) (hR : ∀ w t, ContinuousWithinAt (fun s => D s w) (Ici t) t) :
      Integrable (LoeffenRenaud2010.discountedTerminal X q x 0 1 D) P := by
    obtain ⟨hd,hm,hn,hz⟩ :=
      LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry X x q hx D hD hR
    apply hE.mono' hm.aestronglyMeasurable
    filter_upwards [hEnv] with w hw
    exact (hw.2 x D hd (hn w) (hz w)).2
  refine ⟨fun x hx => H x hx _ ?_ (fun _ _ => continuousWithinAt_const),?_⟩
  · have D0 : ∀ t (w : Ω), rightLimit (fun (_ : ℝ≥0) (_ : Ω) => 0) t w = 0 := by
      intro t w
      exact AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous
        (fun _ _ => 0) w t monotone_const continuousWithinAt_const
    refine ⟨⟨fun _ => rfl, fun _ => monotone_const, fun _ _ => continuousWithinAt_const,
      fun _ => measurable_const⟩, ?_⟩
    intro w t ht
    rw [D0]
    simp only [riskProcess,sub_zero]
    rcases ht with rfl | ht
    · simpa [X.X_zero] using hx
    · by_contra! h
      exact (not_le_of_gt ht) ((iInf_le _ t).trans
        (iInf_le _ (show riskProcess X x (fun _ _ => 0) t w < 0 from by simpa [riskProcess] using h)))
  · intro b x hx hxb
    have Hcap : IsAdmissibleLe X x (ENNReal.ofReal b) (barrierStrategy X x b) :=
      AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier (Ω:=Ω) X x b hx (hx.trans hxb)
    exact H x hx (barrierStrategy X x b) Hcap.1
      (AvramDividend.Classical.barrierStrategy_right_continuous_of_le (Ω:=Ω) X x b hxb)
