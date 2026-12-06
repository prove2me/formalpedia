-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_15
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:40:53.380979+00:00
-- url     : https://prove2.me/submissions/34f32f24-4f43-433d-be11-632d2a1a2c7d

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_51.hex_c0.Thm_Kyprianou_Ch09_Games_sourceModelRealLevyV1
import Theorems.hex_a3.hex_55.Thm_Kyprianou_Ch09_Games_bvIntegerInfimumLowerEnvelopeV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
import Theorems.hex_7e.hex_d3.Thm_Kyprianou_Ch09_positiveMeanCumulantPositiveV1
import Theorems.hex_0f.hex_78.Thm_Kyprianou_Ch09_sourceBVPositiveDriftV1
import Theorems.hex_8a.hex_ac.Thm_Kyprianou_Ch09_sourceBVNegativeMarginalTailsV1
import Theorems.hex_76.hex_3e.Thm_Kyprianou_Ch09_sourceZeroScaleSurvivalShapeV1
import Theorems.hex_43.hex_0c.Thm_Kyprianou_Ch09_strictPutCandidateComparisonFromScaleShapeV1

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem solution : gameStrictLowerComparison := by
  intro Ω m P ip F X ψ d S Jm K δ W hX hBV hJump hMean hM hψ hK hδ hW
  dsimp only
  intro hCrit z hZ₁ hZ₂ hz
  have hA := Games.sourceModelRealLevyV1 P F X hX
  have hE : X 1 =ᵐ[P] fun w => d - S 1 w := by
    filter_upwards [hBV.2.2.2.1] with w hw
    simpa using hw 1
  have hi : Integrable (X 1) P :=
    ((integrable_const (μ := P) d).sub hMean).congr hE.symm
  have hμ : 0 < ∫ w, X 1 w ∂P := by
    rw [integral_congr_ae hE, integral_sub (integrable_const d) hMean]
    simpa [measureReal_def, sub_pos] using hM.2
  have hmom (θ : ℝ) (hθ : 0 ≤ θ) :
      Integrable (fun w => Real.exp (θ * X 1 w)) P ∧
        (∫ w, Real.exp (θ * X 1 w) ∂P) = Real.exp (ψ θ) := by
    simpa using hBV.2.2.1 θ hθ 1
  obtain ⟨hψ0,hψPos⟩ := positiveMeanCumulantPositiveV1 P (X 1) ψ hi hμ hmom
  have hNA : ¬ (∀ᵐ w ∂P, Antitone (fun t => X t w)) := by
    intro ha
    have hle : (fun w => Real.exp (1 * X 1 w)) ≤ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [ha] with w hw
      have h0 := hw (zero_le (a := (1 : ℝ≥0)))
      change X 1 w ≤ X 0 w at h0
      rw [hX.1.start_zero] at h0
      rw [one_mul,←Real.exp_zero]
      exact Real.exp_le_exp.mpr h0
    have hp := integral_mono_ae (hmom 1 zero_le_one).1 (integrable_const 1) hle
    rw [(hmom 1 zero_le_one).2] at hp
    have hp1 : Real.exp (ψ 1) ≤ 1 := by simpa [measureReal_def] using hp
    have hh := Real.exp_lt_exp.mpr hψ
    rw [Real.exp_zero] at hh
    exact (not_le_of_gt hh) hp1
  obtain ⟨D,hD,_,hExp⟩ := bvSourceModelToChapterEightV1 P F X ψ d S Jm hX hBV hNA
  obtain ⟨V,hV,_⟩ := source_result81_scale_exists_positive Ω P D ψ hExp
  have hroot := (hV 0 le_rfl).1
  have hϕ : Phi ψ 0 = 0 := by
    by_contra hn
    have hp : 0 < Phi ψ 0 := lt_of_le_of_ne hroot.2.1.1 (Ne.symm hn)
    exact (hψPos _ hp).ne' hroot.2.1.2
  have hDom : IsScaleTransformDomainBridge ψ 0 := by
    refine ⟨hroot,?_⟩
    rw [hϕ]
    intro θ hθ
    constructor
    · exact hψPos θ
    · intro hθψ
      by_contra! hn
      have he : θ = 0 := le_antisymm hn hθ
      simpa only [he,hψ0,lt_self_iff_false] using hθψ
  have hWv := sourceScaleEqChapterEightV1 ψ 0 W (V 0) hW (hV 0 le_rfl) hDom
  have hmX : ∀ t, AEMeasurable (X t) P := fun t => (hA.1 t).aemeasurable
  have hrX : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.1.cadlag_ae.mono fun w hw t => (hw t).1
  obtain ⟨hDrift,hInteger⟩ := sourceBVPositiveDriftV1 P F X S ψ d Jm hX hBV hMean hM.2
  obtain ⟨Y,_,hY⟩ := Games.bvIntegerInfimumLowerEnvelopeV1 P X S d hBV.1.le
    (fun n => hmX n) hBV.2.2.2.1 (hBV.2.2.2.2.1.mono fun w hw => hw.2) hInteger
  have hLo : ∀ᵐ w ∂P, ∃ a : ℝ, ∀ t : ℝ≥0, a ≤ X t w :=
    hY.mono fun w hw => ⟨Y w,hw⟩
  have hNeg := sourceBVNegativeMarginalTailsV1 P F X S ψ d Jm hX hBV hMean hM.1
  have hd' : DriftsToPositiveInfinity P D.X := by rw [hD]; exact hDrift
  have hShape := sourceZeroScaleSurvivalShapeV1 Ω P D ψ V hExp hV hd'
    (by simpa only [hD] using hmX) (by simpa only [hD] using hrX)
    (by simpa only [hD] using hLo) (by simpa only [hD] using hNeg)
  rw [← hWv] at hShape
  exact strictPutCandidateComparisonFromScaleShapeV1 ψ K z δ W hψ hK hW
    hShape.1 hShape.2 hz
