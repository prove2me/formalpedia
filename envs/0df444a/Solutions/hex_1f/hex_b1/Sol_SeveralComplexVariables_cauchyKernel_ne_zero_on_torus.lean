-- Prove2me | solution 1 for SeveralComplexVariables.cauchyKernel_ne_zero_on_torus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:33:29.906707+00:00
-- url     : https://prove2.me/submissions/cdc80b00-d09b-4bac-9a0e-eacdfad888c4

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4a.hex_e7.Thm_SeveralComplexVariables_torusMap_coord_norm

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {c w : Fin n → ℂ} {R : ℝ} {θ : Fin n → ℝ}
    {i : Fin n} (hR : 0 < R) (hw : ‖w i - c i‖ < R) :
    torusMap c (fun _ => R) θ i ≠ w i := by
  intro h
  have : ‖torusMap c (fun _ => R) θ i - c i‖ = R := torusMap_coord_norm hR.le θ i
  rw [h] at this
  exact hw.not_ge this.ge
end SeveralComplexVariables
