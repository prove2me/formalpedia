-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualGOUIntegralPathwiseRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:44.088064+00:00
-- url     : https://prove2.me/submissions/ac8e0920-26fd-4be7-a5e1-dceea620c6f9

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_6c.hex_ab.Thm_Kyprianou_Ch08_StageB_source_technicalGOUVersionUniqueness_v2
import Theorems.hex_43.hex_8b.Thm_Kyprianou_Ch08_StageB_gouItoApproxPathwiseRepresentationV1
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.CharacteristicFunction

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, M.stochasticIntegral t w =
      Real.exp (M.meanReversion*(t : ℝ))*M.driver.X t w -
        ∫ s in (0 : ℝ)..(t : ℝ),
          M.meanReversion*Real.exp (M.meanReversion*(s.toNNReal : ℝ))*M.driver.X s.toNNReal w := by
  let D := M.driver
  let c := M.meanReversion
  let J : ℝ≥0 → Ω → ℝ := fun t w => Real.exp (c*(t : ℝ))*D.X t w -
    ∫ s in (0 : ℝ)..(t : ℝ), c*Real.exp (c*(s.toNNReal : ℝ))*D.X s.toNNReal w
  have hm (t : ℝ≥0) : AEMeasurable (D.X t) P := by
    have h := (D.levy.stationary_increments 0 t).aemeasurable_fst
    change AEMeasurable (fun w => D.X (0+t) w - D.X 0 w) P at h
    rw [zero_add] at h
    simpa only [congrFun D.levy.start_zero, sub_zero] using h
  have hMesh (t : ℝ≥0) (n : ℕ) : AEMeasurable (gouItoApprox D.X c n t) P := by
    let z : ℕ → ℝ≥0 := fun k => t*((k : ℝ≥0)/((n+1 : ℕ) : ℝ≥0))
    change AEMeasurable (fun w => ∑ k ∈ Finset.range (n+1),
      Real.exp (c*(t : ℝ)*((k : ℝ)/(n+1))) * (D.X (z (k+1)) w-D.X (z k) w)) P
    have hSum := Finset.aemeasurable_sum (Finset.range (n+1))
      (f := fun (k : ℕ) (w : Ω) => Real.exp (c*(t : ℝ)*((k : ℝ)/(n+1))) * (D.X (z (k+1)) w-D.X (z k) w))
      (fun k _ => aemeasurable_const.mul ((hm (z (k+1))).sub (hm (z k))))
    apply hSum.congr
    apply Eventually.of_forall
    intro w
    simp only [Finset.sum_apply]
  have hAe (t : ℝ≥0) : ∀ᵐ w ∂P,
      Tendsto (fun n => gouItoApprox D.X c n t w) atTop (𝓝 (J t w)) := by
    filter_upwards [D.levy.cadlag_ae] with w hw
    exact gouItoApproxPathwiseRepresentationV1 (fun s => D.X s w) hw
      (congrFun D.levy.start_zero w) c M.positiveMeanReversion t
  have hJcad : HasAlmostSureCadlagIntegral P J := by
    filter_upwards [D.levy.cadlag_ae] with w hw
    intro t
    have h := (gouExponentialPathCorrectionCadlagV1 (fun s => D.X s w) hw c).2 t
    exact ⟨h.1,fun _ => h.2⟩
  have hFixed (t : ℝ≥0) : M.stochasticIntegral t =ᵐ[P] J t := by
    apply tendstoInMeasure_ae_unique (u := (atTop : Filter ℕ)) (f := fun n => gouItoApprox D.X c n t)
    · apply tendstoInMeasure_iff_norm.mpr
      simpa only [Real.norm_eq_abs] using M.integralIsIto.2 t
    · exact tendstoInMeasure_of_tendsto_ae (fun n => (hMesh t n).aestronglyMeasurable) (hAe t)
  exact source_technicalGOUVersionUniqueness_v2 Ω P M.stochasticIntegral J M.integralCadlag hJcad hFixed
