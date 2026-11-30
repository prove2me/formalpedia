-- Prove2me | solution 1 for SeveralComplexVariables.cons_mem_closedPolydisc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:33:15.07899+00:00
-- url     : https://prove2.me/submissions/7b9e007b-2729-4498-86a0-746705e554a0

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {c : Fin (n + 1) → ℂ} {R : ℝ} {x : ℂ}
    {y : Fin n → ℂ} (hx : x ∈ closedBall (c 0) R)
    (hy : y ∈ closedPolydisc (c ∘ Fin.succ) R) :
    Fin.cons x y ∈ closedPolydisc c R := by
  intro i _
  refine Fin.cases ?_ ?_ i
  · simpa [Fin.cons_zero] using hx
  · intro j
    simpa [Fin.cons_succ] using hy j (mem_univ _)
end SeveralComplexVariables
