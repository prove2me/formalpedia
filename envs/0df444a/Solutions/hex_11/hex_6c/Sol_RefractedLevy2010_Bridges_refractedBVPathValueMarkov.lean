-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedBVPathValueMarkov
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:37:11.14214+00:00
-- url     : https://prove2.me/submissions/b863d7f7-819a-4370-ba35-49291e4b4943
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b5.hex_29.Thm_RefractedLevy2010_Bridges_rightContinuousProgressive
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_9a.hex_39.Thm_RefractedLevy2010_Bridges_refractedBVStoppedFutureLaw
import Theorems.hex_e0.hex_b0.Thm_RefractedLevy2010_Bridges_refractedRestartRestrictedLaw

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 550000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) (hB : ∀ p, ‖G p‖ ≤ 1) :
    ∃ p : ℝ → ℝ, Measurable p ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        p x = ∫ ω, G (fun s => U s ω) ∂P) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        ∀ q : ℝ, 0 ≤ q →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) * G (fun s => U ((T ω).toNNReal+s) ω) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P := by
  letI := X.isProbability
  obtain ⟨S,Q,J,V,hJ,hQ,hJX,hV,hVe,hLaw⟩ :=
    Bridges.refractedBVStoppedFutureLaw X δ b hδ hBV
  haveI : IsFiniteMeasure Q := hQ ▸ Measure.isFiniteMeasure_map P J
  let K (z : ℝ × S) := G (fun s => V z.1 s z.2)
  have hK : Measurable K := hG.comp (measurable_pi_lambda _ fun s =>
    hV.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  let p (y : ℝ) := ∫ i,K (y,i) ∂Q
  have hp : Measurable p := hK.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨p,hp,?_,?_⟩
  · intro x U hU
    have hRest := Bridges.refractedRestartRestrictedLaw X δ b x hδ.1.le U hU
      P Measure.AbsolutelyContinuous.rfl (fun _ => 0) J hJ (fun t i => i.1 t)
      (fun ω t => by simp [hJX,X.X_zero]) V hV (hQ ▸ hVe)
    have hzero : ∀ᵐ ω ∂P, U 0 ω = x :=
      hU.2.2.mono fun ω hω => by simpa [X.X_zero] using hω 0
    change (∫ i,K (x,i) ∂Q) = _
    have hKx : Measurable (fun i => K (x,i)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [hQ,integral_map hJ.aemeasurable hKx.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hRest,hzero] with ω hω hz
    have hEq : (fun s => V x s (J ω)) = fun s => U s ω := by
      funext s
      simpa only [zero_add,hz] using (hω s).symm
    change G (fun s => V x s (J ω)) = _
    rw [hEq]
  · intro x U hU T hT A hA hAF q hq
    let μ := P.restrict A
    let B (ω : Ω) := ((T ω).toNNReal,stoppedValue U T ω)
    let F (ω : Ω) (s : ℝ≥0) := U ((T ω).toNNReal+s) ω
    let E (t : ℝ≥0) := Real.exp (-q*(t : ℝ))
    have hEm : Measurable E := (measurable_const.mul NNReal.continuous_coe.measurable).exp
    let Φ (z : (ℝ≥0 × ℝ) × S) := (z.1,fun s : ℝ≥0 => V z.1.2 s z.2)
    have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_pi_lambda _ fun s =>
      hV.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))
    let L (z : (ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) := E z.1.1 * G z.2
    have hL : Measurable L := (hEm.comp (measurable_fst.comp measurable_fst)).mul
      (hG.comp measurable_snd)
    have hTm : Measurable T := hT.measurable.mono hT.measurableSpace_le le_rfl
    have hBm : Measurable B := hTm.ennreal_toNNReal.prodMk
      ((measurable_stoppedValue (Bridges.rightContinuousProgressive 𝓕 U hU.1 hU.2.1.2.1) hT).mono
        hT.measurableSpace_le le_rfl)
    have hFm : Measurable F := measurable_pi_lambda _ fun s =>
      hU.2.1.1.comp ((hTm.ennreal_toNNReal.add_const s).prodMk measurable_id)
    have hLaw := hLaw x U hU T hT A hA hAF
    change μ.map (fun ω => (B ω,F ω)) = (((μ.map B).prod Q).map Φ) at hLaw
    haveI : IsFiniteMeasure (μ.map B) := Measure.isFiniteMeasure_map μ B
    have hi : Integrable (L ∘ Φ) ((μ.map B).prod Q) :=
      (integrable_const (1 : ℝ)).mono' (hL.comp hΦ).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          dsimp [L,Φ,Function.comp_def]
          rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le,← Real.norm_eq_abs]
          exact mul_le_one₀ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hq) z.1.1.coe_nonneg)) (norm_nonneg _) (hB _))
    have hO : Measurable (fun z : ℝ≥0 × ℝ => ∫ i, L (Φ (z,i)) ∂Q) :=
      (hL.comp hΦ).stronglyMeasurable.integral_prod_right'.measurable
    have hM : MeasurableSet A := hT.measurableSpace_le _ hA
    change (∫ ω, L (B ω,F ω) ∂μ) = _
    calc
      _ = ∫ z,L z ∂(μ.map (fun ω => (B ω,F ω))) :=
        (integral_map (hBm.prodMk hFm).aemeasurable hL.aestronglyMeasurable).symm
      _ = ∫ z,L (Φ z) ∂((μ.map B).prod Q) := by
        rw [hLaw,integral_map hΦ.aemeasurable hL.aestronglyMeasurable]
      _ = ∫ z, (∫ i,L (Φ (z,i)) ∂Q) ∂(μ.map B) := integral_prod _ hi
      _ = ∫ ω, (∫ i,L (Φ (B ω,i)) ∂Q) ∂μ := integral_map hBm.aemeasurable hO.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hM (μ := P)] with ω hw
        have ht : T ω = ((T ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (hAF ω hw).ne).symm
        have hE : (B ω).2 = U (T ω).toNNReal ω := by
          change U (T ω).untopA ω = _
          have he : (T ω).untopA = (T ω).toNNReal := by
            have ht' : (T ω : WithTop ℝ≥0) = ((T ω).toNNReal : WithTop ℝ≥0) := ht
            rw [ht']
            rfl
          rw [he]
        dsimp only [L,Φ,E]
        change (∫ i, Real.exp (-q*(T ω).toReal)*K ((B ω).2,i) ∂Q) = _
        rw [hE,integral_const_mul]
