-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_sup_impulse_cdf_zero_discount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:00:22.327763+00:00
-- url     : https://prove2.me/submissions/bd1aa1b1-c751-41dc-9d4b-f126cf408cb4

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_0f.hex_a4.Thm_Kyprianou_Ch08_StageB_scaleWeightedIntervalRightContinuousV1
import Theorems.hex_40.hex_83.Thm_Kyprianou_Ch08_StageB_grid_occupation_cdf_zero_discount_cutover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (hW : Kyprianou.Ch08.StageB.HasSourceScaleFamily ψ W)
    (x a d y : ℝ) (hxa : x ≤ a) (ha : 0 ≤ a) (hy : 0 ≤ y) (hd : 0 < d)
    (hStep : W 0 a < W 0 (a+d)) :
    let g := fun t : ℝ≥0 => P {w | (t : WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin D.X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve D.X x a d t w}
    let J := fun q z : ℝ => ∫ t in (0:ℝ)..z, W q t
    AEMeasurable g positiveTimeLebesgue →
    (∀ q : ℝ, 0 < q → W q a < W q (a+d) →
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * g t ∂positiveTimeLebesgue) =
        ENNReal.ofReal (W q (a-x) * ((J q (y+d)-J q y)/(W q (a+d)-W q a)) -
          J q (max (y-x) 0))) →
    (∫⁻ t : ℝ≥0, g t ∂positiveTimeLebesgue) =
      ENNReal.ofReal (W 0 (a-x) * ((J 0 (y+d)-J 0 y)/(W 0 (a+d)-W 0 a)) -
        J 0 (max (y-x) 0)) := by
  intro g J hg hQ
  have hWright (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun q : ℝ => W q z) (𝓝[>] 0) (𝓝 (W 0 z)) := by
    obtain ⟨F,hF,hVal⟩ := Kyprianou.Ch08.StageB.source_result8_3_v2 ψ W hW z hz
    let G := fun q : ℝ => (F (q:ℂ)).re
    have hC : Continuous G :=
      Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)
    have hEq (q : ℝ) (hq : 0 ≤ q) : G q = W q z := by
      dsimp only [G]
      rw [hVal q hq,Complex.ofReal_re]
    have hT : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) :=
      (hC.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [hEq 0 le_rfl] at hT
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hEq q (show 0 < q from hq).le
  have hJright (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun q : ℝ => J q z) (𝓝[>] 0) (𝓝 (J 0 z)) := by
    rcases lt_or_eq_of_le hz with hp | he
    · have h := Kyprianou.Ch08.StageB.scaleWeightedIntervalRightContinuousV1
        ψ W hW z 0 0 hp le_rfl le_rfl
      simpa only [zero_mul,neg_zero,Real.exp_zero,one_mul] using h
    · subst z
      simp only [J,intervalIntegral.integral_same]
      exact tendsto_const_nhds
  exact Kyprianou.Ch08.StageB.grid_occupation_cdf_zero_discount_cutover
    positiveTimeLebesgue g hg W J x a y d hxa ha hy hd hStep hWright hJright hQ
