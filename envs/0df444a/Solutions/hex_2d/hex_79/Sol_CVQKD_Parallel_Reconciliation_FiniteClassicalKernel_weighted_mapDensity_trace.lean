-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.weighted_mapDensity_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:59.83984+00:00
-- url     : https://prove2.me/submissions/3126e558-9493-4261-a638-88783b884364

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {μ : Measure X}
omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem solution (K : FiniteClassicalKernel X I) (c : I → ℝ)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, c i * realTrace (K.mapDensity w μ i)) =
      ∫ x, (∑ i, c i * K.weight i x) * realTrace (w x) ∂μ := by
  have hti (i : I) : Integrable (fun x => K.weight i x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hi i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ i, ∫ x, c i * (K.weight i x * realTrace (w x)) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mapDensity, densityIntegral_trace (K.integrable_weighted hi i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
      exact (integral_const_mul _ _).symm
    _ = ∫ x, ∑ i, c i * (K.weight i x * realTrace (w x)) ∂μ :=
      (integral_finsetSum _ (fun i _ => (hti i).const_mul (c i))).symm
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]
