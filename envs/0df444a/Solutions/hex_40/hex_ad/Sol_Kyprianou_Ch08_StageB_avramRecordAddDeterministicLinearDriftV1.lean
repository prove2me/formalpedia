-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.avramRecordAddDeterministicLinearDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:42:53.187108+00:00
-- url     : https://prove2.me/submissions/8edab006-56ae-42f3-a9d4-d15508e2c4b0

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
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) (c : ℝ) :
    ∃ B : AvramDividend.Classical.SpectrallyNegativeLevy P F,
      B.X = (fun t w => A.X t w+c*(t : ℝ)) ∧
      B.c = A.c+c ∧ B.ν = A.ν ∧ B.σ = A.σ := by
  let Y : ℝ≥0 → Ω → ℝ := fun t w => A.X t w+c*(t : ℝ)
  have hc : Continuous (fun t : ℝ≥0 => c*(t : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  have hDiff (s t : ℝ≥0) : (fun w => Y t w - Y s w) =
      fun w => (A.X t w-A.X s w)+c*((t : ℝ)-s) := by
    funext w
    dsimp [Y]
    ring
  let B : AvramDividend.Classical.SpectrallyNegativeLevy P F :=
    { A with
      X := Y
      c := A.c+c
      X_zero := by intro w; simp [Y,A.X_zero w]
      rightCont := fun w t => (A.rightCont w t).add hc.continuousWithinAt
      leftLim := by
        intro w t ht
        obtain ⟨l,hl⟩ := A.leftLim w t ht
        exact ⟨l+c*(t : ℝ), hl.add hc.continuousWithinAt⟩
      noPosJumps := by
        intro w t l ht hl
        have hh := hl.sub (hc.continuousWithinAt (s := Iio t) (x := t))
        have he : (fun s : ℝ≥0 => Y s w-c*(s : ℝ)) = fun s => A.X s w := by
          funext s
          simp [Y]
        rw [he] at hh
        have h := A.noPosJumps w t (l-c*(t : ℝ)) ht hh
        change A.X t w+c*(t : ℝ) ≤ l
        linarith
      adapted := fun t => (A.adapted t).add measurable_const
      indepIncrements := by
        intro s t hst
        have hbase := A.indepIncrements s t hst
        rw [hDiff]
        let U : Ω → ℝ := fun w => A.X t w - A.X s w
        let M : MeasurableSpace Ω := MeasurableSpace.comap U (inferInstance : MeasurableSpace ℝ)
        have hm : Measurable[M] U := Measurable.of_comap_le le_rfl
        have hm' : Measurable[M] (fun w => U w+c*((t : ℝ)-s)) := hm.add measurable_const
        have hv : MeasurableSpace.comap (fun w => U w+c*((t : ℝ)-s))
            (inferInstance : MeasurableSpace ℝ) ≤ M := measurable_iff_comap_le.mp hm'
        exact indep_of_indep_of_le_left (_mΩ := mΩ) hbase hv
      stationaryIncrements := by
        intro s t hst
        rw [hDiff, ← NNReal.coe_sub hst]
        exact (A.stationaryIncrements s t hst).comp (measurable_id.add measurable_const)
      laplace := by
        intro t b hb
        obtain ⟨hInt,hLap⟩ := A.laplace t b hb
        have hf : (fun w => Real.exp (b*Y t w)) =
            fun w => Real.exp (b*c*(t : ℝ)) * Real.exp (b*A.X t w) := by
          funext w
          rw [← Real.exp_add]
          congr 1
          dsimp [Y]
          ring
        rw [hf]
        refine ⟨hInt.const_mul _,?_⟩
        rw [integral_const_mul,hLap,← Real.exp_add]
        congr 1
        unfold AvramDividend.Classical.laplaceExponent
        ring }
  exact ⟨B,rfl,rfl,rfl,rfl⟩
