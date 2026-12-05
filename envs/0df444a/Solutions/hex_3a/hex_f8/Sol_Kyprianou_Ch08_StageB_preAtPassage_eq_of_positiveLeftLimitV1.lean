-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.preAtPassage_eq_of_positiveLeftLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:52.369243+00:00
-- url     : https://prove2.me/submissions/fafb7524-d258-4e1f-8644-94a5bd24ad24

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (w : Ω) (t : ℝ≥0) (v : ℝ)
    (hL : IsLeftLimit Y t w v) :
    preAtPassage Y (t : WithTop ℝ≥0) w = v := by
  have he : ∃ z, IsPrePassageValue Y (t : WithTop ℝ≥0) w z := ⟨v,t,rfl,hL⟩
  have hp : IsPrePassageValue Y (t : WithTop ℝ≥0) w
      (preAtPassage Y (t : WithTop ℝ≥0) w) := Classical.epsilon_spec he
  obtain ⟨s,hs,hS⟩ := hp
  have hst := WithTop.coe_inj.mp hs
  subst s
  let _ : (𝓝[<] t : Filter ℝ≥0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hL.1⟩
  exact tendsto_nhds_unique hS.2 hL.2
