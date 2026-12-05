-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentZeroLandingAndClaimIntensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:16.633849+00:00
-- url     : https://prove2.me/submissions/aa6db2e7-87c4-4de7-8dea-77dcdbd6ee82

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_86.hex_b8.Thm_Kyprianou_Ch08_StageB_claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) [SFinite ν] (A : Set (ℝ × ℝ)) (hA : MeasurableSet A)
    (ρ : ℝ → ℝ≥0∞) (hρ : Measurable ρ) :
    let V := (volume : Measure ℝ).restrict (Ici 0)
    let U := V.withDensity ρ
    let g₀ := fun y : ℝ => ν {z : ℝ | y+z=0}
    let g := fun y : ℝ => ν {z : ℝ | (y,y+z) ∈ A ∧ y+z<0}
    Measurable g₀ ∧ Measurable g ∧ (∫⁻ y, g₀ y ∂U) = 0 ∧
       (∫⁻ y, g y ∂U) = ∫⁻ y in Ici (0 : ℝ), ρ y * g y ∂volume := by
  intro V U g₀ g
  have hZ : MeasurableSet {p : ℝ × ℝ | p.1+p.2=0} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have hR : MeasurableSet {p : ℝ × ℝ | (p.1,p.1+p.2) ∈ A ∧ p.1+p.2<0} :=
    (hA.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd))).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have k₀ : Measurable g₀ := measurable_measure_prodMk_left hZ
  have k : Measurable g := measurable_measure_prodMk_left hR
  refine ⟨k₀,k,?_,?_⟩
  · have hz := (lintegral_eq_zero_iff k₀).mp (claimJumpToZeroDiagonalHasZeroLebesgueIntegralV1 ν)
    have hRV : V ≪ (volume : Measure ℝ) := Measure.restrict_le_self.absolutelyContinuous
    have hUA : U ≪ (volume : Measure ℝ) := (withDensity_absolutelyContinuous _ _).trans hRV
    exact (lintegral_eq_zero_iff k₀).mpr (hUA.ae_le hz)
  · exact lintegral_withDensity_eq_lintegral_mul V hρ k
