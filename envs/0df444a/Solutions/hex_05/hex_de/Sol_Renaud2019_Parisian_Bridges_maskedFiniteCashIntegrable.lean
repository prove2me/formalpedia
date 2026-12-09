-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.maskedFiniteCashIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:13.082195+00:00
-- url     : https://prove2.me/submissions/038dfb57-c7d5-48bd-8ea9-fa46812dee78

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (T : ℝ) (hT : 0 ≤ T) (hDi : Integrable (D (T+1).toNNReal) P)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB : ∀ t ω, 0 ≤ B t ω ∧ B t ω ≤ 1) (A : Set (ℝ × Ω)) (hA : MeasurableSet A) :
    let V (ω : Ω) := ∫ t in {t : ℝ | (t,ω) ∈ A}, B t ω
      ∂(dividendMeasure D ω).restrict (Icc 0 T)
    let W (ω : Ω) := ∫⁻ t in {t : ℝ | (t,ω) ∈ A}, ENNReal.ofReal (B t ω)
      ∂(dividendMeasure D ω).restrict (Icc 0 T)
    (∀ ω, 0 ≤ V ω ∧ V ω ≤ D (T+1).toNNReal ω) ∧ Integrable V P ∧ Measurable W ∧
      (∫⁻ ω,W ω ∂P) = ENNReal.ofReal (∫ ω,V ω ∂P) := by
  classical
  dsimp only
  let V (ω : Ω) := ∫ t in {t : ℝ | (t,ω) ∈ A}, B t ω
    ∂(dividendMeasure D ω).restrict (Icc 0 T)
  let W (ω : Ω) := ∫⁻ t in {t : ℝ | (t,ω) ∈ A}, ENNReal.ofReal (B t ω)
    ∂(dividendMeasure D ω).restrict (Icc 0 T)
  have he (ω : Ω) : ENNReal.ofReal (V ω) = W ω := by
    let μ := (dividendMeasure D ω).restrict (Icc 0 T)
    let S : Set ℝ := {t | (t,ω) ∈ A}
    letI : IsFiniteMeasure μ := (Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure D hD ω T hT).2.1
    have I : IntegrableOn (fun t => B t ω) S μ :=
      Integrable.of_mem_Icc _ _ (hBm.comp (measurable_id.prodMk measurable_const)).aemeasurable
        (Eventually.of_forall (fun t => hB t ω))
    exact ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall (fun t => (hB t ω).1))
  have hwd (ω) : W ω ≤ ENNReal.ofReal (D (T+1).toNNReal ω) := by
    let μ := (dividendMeasure D ω).restrict (Icc 0 T)
    let S : Set ℝ := {t | (t,ω) ∈ A}
    have H : W ω ≤ ∫⁻ t in S,(1:ℝ≥0∞) ∂μ := by
      exact lintegral_mono (fun t => by simpa using ENNReal.ofReal_le_ofReal (hB t ω).2)
    have H' : (∫⁻ t in S,(1:ℝ≥0∞) ∂μ) ≤ μ univ := by
      simpa using (measure_mono (μ := μ) (subset_univ S))
    exact H.trans (H'.trans
      (Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure D hD ω T hT).1)
  have hVb (ω : Ω) : 0 ≤ V ω ∧ V ω ≤ D (T+1).toNNReal ω := by
    have H : 0 ≤ V ω := integral_nonneg (fun t => (hB t ω).1)
    have hD₀ : 0 ≤ D (T+1).toNNReal ω := by
      simpa only [hD.1 ω] using hD.2.1 ω (show (0:ℝ≥0) ≤ (T+1).toNNReal from bot_le)
    exact ⟨H,(ENNReal.ofReal_le_ofReal_iff hD₀).1 ((he ω).trans_le (hwd ω))⟩
  have hmW : Measurable W := by
    obtain ⟨κ,hκ,hKd⟩ := dividendMeasure_global_sfinite_kernel_exists D hD
    letI : IsSFiniteKernel κ := hκ
    let K : Set (Ω × ℝ) := {z | (z.2,z.1) ∈ A ∧ z.2 ∈ Icc 0 T}
    have hK : MeasurableSet K := (measurable_swap hA).inter (measurable_snd measurableSet_Icc)
    let f := K.indicator (fun z : Ω × ℝ => ENNReal.ofReal (B z.2 z.1))
    have hm : Measurable f := (((hBm.comp measurable_swap).ennreal_ofReal)).indicator hK
    have heW (ω : Ω) : W ω = ∫⁻ t,f (ω,t) ∂κ ω := by
      let S : Set ℝ := {t | (t,ω) ∈ A}
      have hs : MeasurableSet S := (measurable_id.prodMk measurable_const) hA
      change ∫⁻ t in S, ENNReal.ofReal (B t ω) ∂(dividendMeasure D ω).restrict (Icc 0 T) = _
      rw [Measure.restrict_restrict hs,← hKd ω,← lintegral_indicator (hs.inter measurableSet_Icc)]
      rfl
    rw [show W = (fun ω => ∫⁻ t,f (ω,t) ∂κ ω) from funext heW]
    exact hm.lintegral_kernel_prod_right'
  have hmV : Measurable V := by
    have hEq : V = fun ω => (W ω).toReal := funext (fun ω => by rw [← he ω,ENNReal.toReal_ofReal (hVb ω).1])
    rw [hEq]
    exact hmW.ennreal_toReal
  have hVi : Integrable V P := hDi.mono' hmV.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hVb ω).1]; exact (hVb ω).2))
  refine ⟨hVb,hVi,hmW,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hVi (Eventually.of_forall (fun ω => (hVb ω).1))]
  exact lintegral_congr_ae (Eventually.of_forall (fun ω => (he ω).symm))
