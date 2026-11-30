-- Prove2me | Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
-- name    : PalomarSnapshot_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T13:26:56.688298+00:00
-- url     : https://prove2.me/theorems/66318607-727f-54cd-8ce3-d96dce313bc1
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
namespace PalomarSnapshot
variable {ι : Type*} [Fintype ι]
def simplex : Set (ι → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}
def interior : Set (ι → ℝ) := {u | u ∈ simplex ∧ ∀ i, 0 < u i}
def chart (i : ι) (x : {j : ι // j ≠ i} → ℝ) : ι → ℝ :=
  (Equiv.funSplitAt i ℝ).symm (1 - ∑ j, x j, x)
def simplexMeasure : Measure (ι → ℝ) :=
  if h : Nonempty ι then Measure.map (chart (Classical.choice h)) volume else 0
def density (b : ι → ℂ) (u : ι → ℝ) : ℂ :=
  interior.indicator (fun u => ∏ i, (u i : ℂ) ^ (b i - 1) / Gamma (b i)) u
def average (b z : ι → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ u in simplex, density b u * f (∑ i, (u i : ℂ) * z i) ∂simplexMeasure
def realDirichlet (b : ι → ℝ) : Measure (ι → ℝ) :=
  simplexMeasure.withDensity (fun u => ENNReal.ofReal
    ((1 / ((∏ i, Real.Gamma (b i)) / Real.Gamma (∑ i, b i))) *
      interior.indicator (fun u => ∏ i, u i ^ (b i - 1)) u))
def coordDeriv (i : ι) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  deriv (fun w => f (Function.update z i w)) (z i)
def regR {ι : Type*} [Fintype ι] (t : ℂ) (b z : ι → ℂ) : ℂ :=
  DirichletTransform.regCarlsonRSlit t b z
abbrev regL (t : ℂ) (b z : ι → ℂ) : ℂ := deriv (fun s => regR s b z) t
end PalomarSnapshot
end


