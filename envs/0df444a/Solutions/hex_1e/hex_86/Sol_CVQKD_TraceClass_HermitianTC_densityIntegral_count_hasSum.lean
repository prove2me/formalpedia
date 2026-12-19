-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.densityIntegral_count_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:56.739093+00:00
-- url     : https://prove2.me/submissions/7fde39c6-8f74-43a8-913e-e95f6aeff615

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

section
/-! Positive series converge in the genuine trace norm when their ambient
operator sum and scalar trace sum agree. Completeness of the trace-class
subtype is neither assumed nor used. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem positive_hasSum_of_operator_trace {f : I → HermitianTC H} {T : HermitianTC H}
    (hp : ∀ i, Positive (f i)) (ho : HasSum (fun i => operator (f i)) (operator T))
    (ht : HasSum (fun i => realTrace (f i)) (realTrace T)) : HasSum f T := by
  have herr (s : Finset I) : ‖T - ∑ i ∈ s, f i‖ = realTrace T - ∑ i ∈ s, realTrace (f i) := by
    have hle : operator (∑ i ∈ s, f i) ≤ operator T := by
      simp only [map_sum]
      exact sum_le_hasSum s (fun i _ => (nonneg_iff_isPositive _).mpr (hp i)) ho
    change traceNorm (T - ∑ i ∈ s, f i) = _
    rw [((operator_le_iff_positive_sub _ _).mp hle).traceNorm_eq, map_sub, map_sum]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [SummationFilter.unconditional, sub_self, ← herr, norm_sub_rev]
    using ht.const_sub (realTrace T)
end CVQKD.TraceClass.HermitianTC
end

/-! Positive series converge in the genuine trace norm when their ambient
operator sum and scalar trace sum agree. Completeness of the trace-class
subtype is neither assumed nor used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution [SeparableSpace H]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {f : I → HermitianTC H} (hi : Integrable f Measure.count) (hp : ∀ i, Positive (f i)) :
    HasSum f (densityIntegral f Measure.count) := by
  have hpa : ∀ᵐ i ∂Measure.count, Positive (f i) := Eventually.of_forall hp
  apply positive_hasSum_of_operator_trace hp
  · rw [densityIntegral_operator hi hpa, ambientIntegral,
      integral_countable (ambient_integrable hi)]
    simpa using (integrable_count_iff.mp (ambient_integrable hi)).of_norm.hasSum
  · have hti : Integrable (fun i => realTrace (f i)) Measure.count := traceCLM.integrable_comp hi
    rw [densityIntegral_trace hi hpa, integral_countable hti]
    simpa using (integrable_count_iff.mp hti).of_norm.hasSum
