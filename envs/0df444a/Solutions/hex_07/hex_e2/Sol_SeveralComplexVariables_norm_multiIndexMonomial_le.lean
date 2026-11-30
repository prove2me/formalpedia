-- Prove2me | solution 1 for SeveralComplexVariables.norm_multiIndexMonomial_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:31.763642+00:00
-- url     : https://prove2.me/submissions/fdda3e5d-57be-4586-84ef-cbbfe8de2419

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {d n : ℕ} (m : Fin d → ℕ)
    (hm : ∑ i, m i = n) : ‖multiIndexMonomial m hm‖ ≤ 1 := by
  rw [multiIndexMonomial, ContinuousMultilinearMap.norm_domDomCongr]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra]
  simp only [one_mul]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun q _ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  simpa using norm_le_pi_norm w q.1
end SeveralComplexVariables
