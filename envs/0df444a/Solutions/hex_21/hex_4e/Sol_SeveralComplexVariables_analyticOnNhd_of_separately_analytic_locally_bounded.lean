-- Prove2me | solution 1 for SeveralComplexVariables.analyticOnNhd_of_separately_analytic_locally_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:11.739087+00:00
-- url     : https://prove2.me/submissions/1af58d37-479a-4244-b7a9-9f566006e3d1

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Theorems.hex_b1.hex_4b.Thm_SeveralComplexVariables_exists_lipschitzOnWith_of_separately_analytic_locally_bounded
public import Theorems.hex_d1.hex_45.Thm_SeveralComplexVariables_analyticOnNhd_pi_of_analyticOnNhd_update


set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution
    {U : Set (ι → ℂ)} {f : (ι → ℂ) → F} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun w => f (update z i w)) (z i))
    (hb : ∀ c ∈ U, ∃ M : ℝ, ∀ᶠ z in 𝓝 c, ‖f z‖ ≤ M) : AnalyticOnNhd ℂ f U := by
  apply analyticOnNhd_pi_of_analyticOnNhd_update hU _ hf
  apply continuousOn_of_forall_continuousAt
  intro c hc
  obtain ⟨r, hr, C, hC⟩ := exists_lipschitzOnWith_of_separately_analytic_locally_bounded
    hU hf hc (hb c hc)
  exact hC.continuousOn.continuousAt (closedBall_mem_nhds _ hr)
end SeveralComplexVariables
