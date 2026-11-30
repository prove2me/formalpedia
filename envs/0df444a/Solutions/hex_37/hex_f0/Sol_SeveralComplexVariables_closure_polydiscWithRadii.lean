-- Prove2me | solution 1 for SeveralComplexVariables.closure_polydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:28:58.641904+00:00
-- url     : https://prove2.me/submissions/65ba7131-0b0e-45e7-a31f-5e8cc2ee8d0d

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} (c : ι → ℂ) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) :
    closure (polydiscWithRadii c r) = closedPolydiscWithRadii c r := by
  simp only [polydiscWithRadii, closedPolydiscWithRadii, closure_pi_set,
    closure_ball _ (ne_of_gt (hr _))]
end SeveralComplexVariables
