-- Prove2me | solution 1 for FD1D.V5.exists_stationary_rmsSquaredCost_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:52:17.543201+00:00
-- url     : https://prove2.me/submissions/55098da4-03c5-48a2-88ba-2d29ead6646f

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Theorems.hex_d2.hex_70.Thm_FD1D_V5_parameterizedKernel_irreducible
import Theorems.hex_c4.hex_a9.Thm_FD1D_V5_parameterizedKernel_hasPositiveLoops
import Theorems.hex_7c.hex_85.Thm_FD1D_V5_stationary_sqrt_expected_squaredCostEnvelope_le
import Theorems.hex_be.hex_27.Thm_FD1D_FiniteKernel_exists_stationary
import Theorems.hex_b3.hex_c2.Thm_FD1D_FiniteKernel_tendsto_expect_iterate


set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}
namespace FD1D.V5
theorem _root_.solution
    {m : ℕ} (hm : 1 ≤ m)
    (mu0 : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m)) :
    ∃ pi : FiniteLaw
        (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary pi ∧
      Tendsto (rmsSquaredCostExpectation m hm mu0) atTop
        (nhds (Real.sqrt
          (pi.expect (parameterizedSquaredCostEnvelope m)))) ∧
      Real.sqrt (pi.expect (parameterizedSquaredCostEnvelope m)) ≤
        (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by
  obtain ⟨pi, hpi⟩ := (parameterizedKernel m hm).exists_stationary
  have hconv :=
    FiniteKernel.tendsto_expect_iterate
      (parameterizedKernel m hm)
      (parameterizedKernel_irreducible hm)
      (parameterizedKernel_hasPositiveLoops hm)
      pi hpi mu0 (parameterizedSquaredCostEnvelope m)
  refine ⟨pi, hpi, ?_, stationary_sqrt_expected_squaredCostEnvelope_le hm pi hpi⟩
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hconv
end FD1D.V5
