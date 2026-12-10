-- Prove2me | solution 1 for Mata2024.Bridges.negativeBandCountZeroWithoutEarlyJump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:48:49.973073+00:00
-- url     : https://prove2.me/submissions/33d548b6-4c6e-47b2-b185-dcd3a2e4095e

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (T U : ℝ≥0) (hUT : U<T) (a : ℝ) (ha : a<0)
    (h : ¬∃ t : ℝ≥0, 0<t ∧ t<T ∧ ∃ l : ℝ,
      Tendsto X (𝓝[<] t) (𝓝 l) ∧ X t<l) :
    pathJumpMeasure (fun t (_ : Unit) => X t) (fun t (_ : Unit) => leftLim X t) ()
      (Ioc (0:ℝ) (U:ℝ) ×ˢ Iic a) = 0 := by
  let f (t : ℝ≥0) := ((t:ℝ),X t-leftLim X t)
  let μ := (Measure.count : Measure ℝ≥0).restrict {t | 0<t ∧ X t ≠ leftLim X t}
  let B := Ioc (0:ℝ) (U:ℝ) ×ˢ Iic a
  change μ.map f B = 0
  by_cases hm : AEMeasurable f μ
  · rw [Measure.map_apply_of_aemeasurable hm (measurableSet_Ioc.prod measurableSet_Iic)]
    have H : f ⁻¹' B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      change ((t:ℝ),X t-leftLim X t) ∈ B at ht
      have ht0 : 0<t := by exact_mod_cast ht.1.1
      have htU : t≤U := by exact_mod_cast ht.1.2
      have hNeg : X t-leftLim X t < 0 := (show X t-leftLim X t ≤ a from ht.2).trans_lt ha
      obtain ⟨l,hl⟩ := (hX t).2
      haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
      have he := leftLim_eq_of_tendsto hl
      rw [he] at hNeg
      exact h ⟨t,ht0,htU.trans_lt hUT,l,hl,sub_neg.mp hNeg⟩
    rw [H,measure_empty]
  · simp [Measure.map_of_not_aemeasurable hm]
