-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_volterra_solution_log_convex
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:17:01.654237+00:00
-- url     : https://prove2.me/submissions/90565c36-d8bd-42db-a6d7-fe34472a70a2

import Theorems.hex_3f.hex_8c.Thm_LoeffenRenaud2010_Bridges_positive_log_convex_normalized_mesh
import Theorems.hex_b1.hex_f0.Thm_LoeffenRenaud2010_Bridges_convergence_of_volterra_mesh
import Theorems.hex_12.hex_0f.Thm_LoeffenRenaud2010_Bridges_floor_mesh_coordinates_and_values
import Theorems.hex_c9.hex_c0.Thm_LoeffenRenaud2010_Bridges_log_convex_from_mesh_limits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (f z : ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hfP : ∀ x > 0, 0 < f x) (hzP : ∀ x > 0, 0 < z x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hZ : ∀ x ≥ (0 : ℝ), z x = f x + ∫ y in (0 : ℝ)..x, f y*z (x-y))
    (hDiscrete : ∀ (a u : ℕ → ℝ), a 0 = 0 → LoeffenRenaud2010.LogConvexSeq a 1 →
      u 0 = 1 → (∀ n : ℕ, 0 < n → u n = ∑ k ∈ Finset.Icc 1 n, u (n-k)*a k) →
      LoeffenRenaud2010.LogConvexSeq u 0) :
    LoeffenRenaud2010.LogConvex z := by
  let h (n : ℕ) := (((n+1 : ℕ) : ℝ))⁻¹
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hvExists (n : ℕ) := LoeffenRenaud2010.Bridges.positive_log_convex_normalized_mesh f hfP hlog hDiscrete (h n) (hh n)
  choose v hvR hvP hvLC using hvExists
  have hApprox (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
      ∃ δ > 0, ∀ n j : ℕ, h n < δ → 0 < j → (j : ℝ)*h n ≤ T →
        |v n j - z (j*h n)| ≤ ε := by
    obtain ⟨δ,hδ,H⟩ := LoeffenRenaud2010.Bridges.convergence_of_volterra_mesh f z M T ε hM hT hε hf hz hfB hZ
    exact ⟨δ,hδ,fun n j hd hj hT => H (h n) (hh n) hd (v n) (hvR n) j hj hT⟩
  obtain ⟨hI,hC,hV⟩ := LoeffenRenaud2010.Bridges.floor_mesh_coordinates_and_values z hz h hh hlim v hApprox
  exact Or.inr ⟨hzP, LoeffenRenaud2010.Bridges.log_convex_from_mesh_limits z hzP h hh v hvP hvLC
    (fun x n => ⌊x / h n⌋₊) hI hC hV⟩
