-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalSourceModelBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:28:19.313632+00:00
-- url     : https://prove2.me/submissions/5c08c0d3-53c8-4f0d-a420-21493505915f

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_63.Thm_RefractedLevy2010_Bridges_canonicalPathPushforward
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∃ (S : Type) (mS : MeasurableSpace S), letI : MeasurableSpace S := mS
      ∃ (Q : Measure S) (hQprob : IsProbabilityMeasure Q), letI := hQprob
        ∃ (D : SpectrallyNegativeModel S Q) (ψ : ℝ → ℝ) (J : Ω → S) (A : ℝ → ℝ → ℝ),
          Measurable J ∧ Q = Measure.map J P ∧ (∀ t ω, D.X t (J ω) = X.X t ω) ∧
          Measurable (Function.uncurry D.X) ∧
          (∀ w t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t) ∧
          IsLaplaceExponent (SpectrallyNegativeModel.toData Q D) ψ ∧ HasSourceScaleFamily ψ A ∧ A q = W := by
  let δ := @ite ℝ X.BoundedVariation (Classical.propDecidable _) (X.drift / 2) 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hB,h⟩)
      simp [Standing,δ,hB,half_pos hd,half_lt_self hd]
    · simp [Standing,δ,hB]
  obtain ⟨θ,hθ,hh⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hPos := hq.trans_lt (hh θ le_rfl).2
  obtain ⟨S,mS,Q,G,Y,hY,J,hJ,hQ,hJY⟩ := RefractedLevy2010.Bridges.canonicalPathPushforward X
  letI : MeasurableSpace S := mS
  letI := Y.isProbability
  have hYpos : 0 < Y.ψ θ := by rwa [hY]
  have hNA : ¬ ∀ᵐ w ∂Q, Antitone (fun t => Y.X t w) := by
    intro h
    have hb : ∀ᵐ w ∂Q, Real.exp (θ*Y.X 1 w) ≤ 1 := by
      filter_upwards [h] with w hw
      have he : Y.X 1 w ≤ Y.X 0 w := hw (show (0 : ℝ≥0) ≤ 1 by positivity)
      rw [Y.X_zero w] at he
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hθ) he)
    have he := integral_mono_ae (Y.laplace 1 θ (zero_le_one.trans hθ)).1 (integrable_const _) hb
    rw [(Y.laplace 1 θ (zero_le_one.trans hθ)).2] at he
    have hz : Real.exp (Y.ψ θ) ≤ 1 := by simpa [SpectrallyNegativeLevy.ψ] using he
    exact hYpos.not_ge (Real.exp_le_one_iff.mp hz)
  obtain ⟨D,hD,hLap⟩ := chapter_eight_source_model_of_avram Q G Y
    (avram_source_is_levy_process Q G Y)
    (rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont)
    hNA Y.ψ (fun _ _ => rfl)
  obtain ⟨A,hA,_⟩ := source_result81_scale_exists_positive S Q D Y.ψ hLap
  have hW' : IsScaleFunction Y q W := by simpa only [IsScaleFunction,hY] using hW
  have hDom := (source_result81_levy_root_domain Y hNA).2 q hq
  have hSource : IsQScale Y.ψ q W := (lawScale_iff_published_of_rootDomain Y q W hDom).2 ⟨hq,hW'⟩
  let A' : ℝ → ℝ → ℝ := fun q' => if q'=q then W else A q'
  have hA' : HasSourceScaleFamily Y.ψ A' := by
    intro q' hq'
    by_cases h : q'=q
    · subst q'
      simpa [A'] using hSource
    · simpa [A',h] using hA q' hq'
  refine ⟨S,mS,Q,Y.isProbability,D,Y.ψ,J,A',hJ,hQ,?_,?_,?_,hLap,hA',?_⟩
  · simpa only [hD] using hJY
  · rw [hD]
    exact rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont
  · simpa only [hD] using Y.rightCont
  · simp [A']
