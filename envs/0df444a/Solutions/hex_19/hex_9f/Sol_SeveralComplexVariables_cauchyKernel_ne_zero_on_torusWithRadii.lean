-- Prove2me | solution 1 for SeveralComplexVariables.cauchyKernel_ne_zero_on_torusWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:25.447115+00:00
-- url     : https://prove2.me/submissions/8d8a3d6a-2efa-4dce-bb43-0e86edb7c42e

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_77.hex_f8.Thm_SeveralComplexVariables_torusMap_coord_normWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {c w : Fin n → ℂ}
    {r : Fin n → ℝ} {θ : Fin n → ℝ} {i : Fin n}
    (hr : ∀ i, 0 < r i) (hw : ‖w i - c i‖ < r i) : torusMap c r θ i ≠ w i := by
  intro h
  have H := torusMap_coord_normWithRadii (c := c) (fun j => (hr j).le) θ i
  rw [h] at H
  exact hw.ne H
end SeveralComplexVariables
