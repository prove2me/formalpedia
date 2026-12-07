-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.same_rational_path_law_couples_right_continuous_paths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:47:54.830693+00:00
-- url     : https://prove2.me/submissions/7720b004-e7be-4dcb-9ed4-b2db2bf15146

import Theorems.hex_3c.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_same_observable_law_couples_original_space
import Theorems.hex_b7.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_paths_eq_of_rational_observations

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] (P : Measure Ω) (R : Measure D)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (Y : ℝ≥0 → Ω → ℝ≥0∞) (V : ℝ≥0 → D → ℝ≥0∞)
    (hYm : ∀ t, Measurable (Y t)) (hVm : ∀ t, Measurable (V t))
    (hY : ∀ᵐ w ∂P, ∀ t, Tendsto (fun u => Y u w) (𝓝[Set.Ici t] t) (𝓝 (Y t w)))
    (hV : ∀ᵐ w ∂R, ∀ t, Tendsto (fun u => V u w) (𝓝[Set.Ici t] t) (𝓝 (V t w)))
    (hSame : P.map (fun w (q : ℚ) => Y (Real.toNNReal (q : ℝ)) w) =
      R.map (fun w (q : ℚ) => V (Real.toNNReal (q : ℝ)) w)) :
    ∃ Q : Measure (Ω × D), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd = R ∧ ∀ᵐ w ∂Q, ∀ t, Y t w.1 = V t w.2 := by
  let f (w : Ω) (q : ℚ) := Y (Real.toNNReal (q : ℝ)) w
  let g (w : D) (q : ℚ) := V (Real.toNNReal (q : ℝ)) w
  have hf : Measurable f := measurable_pi_lambda _ fun _ => hYm _
  have hg : Measurable g := measurable_pi_lambda _ fun _ => hVm _
  obtain ⟨Q,hQ,hF,hS,hEq⟩ := Kyprianou.Ch10.LampertiRepair.same_observable_law_couples_original_space P R f g hf hg hSame
  have hY' : ∀ᵐ w ∂Q, ∀ t, Tendsto (fun u => Y u w.1) (𝓝[Set.Ici t] t) (𝓝 (Y t w.1)) := by
    rw [← hF] at hY
    exact ae_of_ae_map measurable_fst.aemeasurable hY
  have hV' : ∀ᵐ w ∂Q, ∀ t, Tendsto (fun u => V u w.2) (𝓝[Set.Ici t] t) (𝓝 (V t w.2)) := by
    rw [← hS] at hV
    exact ae_of_ae_map measurable_snd.aemeasurable hV
  refine ⟨Q,hQ,hF,hS,?_⟩
  filter_upwards [hEq,hY',hV'] with w hw hy hv
  exact congrFun (Kyprianou.Ch10.LampertiRepair.right_continuous_paths_eq_of_rational_observations
    (fun t => Y t w.1) (fun t => V t w.2) hy hv (congrFun hw))
