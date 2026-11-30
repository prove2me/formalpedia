-- Prove2me | solution 1 for Kyprianou.Ch05.pointFamilyNullSetNoActiveMarkV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:02:26.818057+00:00
-- url     : https://prove2.me/submissions/e8e19fee-cab3-4854-ab37-ca6c9217fd8f

import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace E] (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → E)
    (w : Ω) (B : Set E) (hB : MeasurableSet B)
    (hz : poissonRandomMeasure K Z w B = 0)
    (i : ℕ × ℕ) (hi : i.2 < K i.1 w) : Z i.1 i.2 w ∉ B := by
  classical
  let g : E → ENNReal := B.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hB
  have he : (∫⁻ z, g z ∂(poissonRandomMeasure K Z w)) = 0 := by
    dsimp [g]
    rw [lintegral_indicator hB,lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,hz]
  rw [pointFamilyPairLIntegralV1 K Z w g hg,ENNReal.tsum_eq_zero] at he
  have hii := he i
  rw [if_pos hi] at hii
  intro hb
  have heq : g (Z i.1 i.2 w) = 1 := Set.indicator_of_mem hb _
  rw [heq] at hii
  exact one_ne_zero hii
