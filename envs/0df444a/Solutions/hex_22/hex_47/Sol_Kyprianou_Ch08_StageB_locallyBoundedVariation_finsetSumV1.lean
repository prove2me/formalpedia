-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.locallyBoundedVariation_finsetSumV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:06.775812+00:00
-- url     : https://prove2.me/submissions/48836876-7d06-40a8-ba91-2fb62f6ef028

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {α ι : Type*} [LinearOrder α] (S : Finset ι) (f : ι → α → ℝ) (s : Set α)
    (hf : ∀ i ∈ S, LocallyBoundedVariationOn (f i) s) :
    LocallyBoundedVariationOn (fun t => ∑ i ∈ S, f i t) s := by
  intro a b ha hb
  let K := s ∩ Icc a b
  have hSum : eVariationOn (fun t => ∑ i ∈ S, f i t) K ≤
      ∑ i ∈ S, eVariationOn (f i) K := by
    apply iSup_le
    rintro ⟨n,⟨u,hum,huK⟩⟩
    calc
      _ ≤ ∑ k ∈ Finset.range n, ∑ i ∈ S, edist (f i (u (k+1))) (f i (u k)) := by
        apply Finset.sum_le_sum
        intro k hk
        change edist (∑ i ∈ S, f i (u (k+1))) (∑ i ∈ S, f i (u k)) ≤ _
        simp only [edist_eq_enorm_sub, ← Finset.sum_sub_distrib]
        exact enorm_sum_le _ _
      _ = ∑ i ∈ S, ∑ k ∈ Finset.range n, edist (f i (u (k+1))) (f i (u k)) :=
        Finset.sum_comm
      _ ≤ ∑ i ∈ S, eVariationOn (f i) K := Finset.sum_le_sum fun _ _ => eVariationOn.sum_le hum huK
  exact ne_of_lt (lt_of_le_of_lt hSum (ENNReal.sum_lt_top.mpr fun i hi => (hf i hi a b ha hb).lt_top))
