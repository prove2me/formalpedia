-- Prove2me | Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
-- name    : Dirichlet_Complex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:34:58.843117+00:00
-- url     : https://prove2.me/theorems/144caf7c-7473-4623-b93f-373dfd480a2c
-- title:
--   Complex
-- statement:
--   Definitions and structural lemmas for Complex, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex.lean

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
@[expose] public section
noncomputable section ComplexDirichlet
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
def regDirichletDensity (b : ι → ℂ) (u : ι → ℝ) : ℂ :=
  stdSimplexInterior.indicator (fun u ↦ ∏ i, (u i : ℂ) ^ (b i - 1) / Gamma (b i)) u
def complexDirichletDensity (b : ι → ℂ) (u : ι → ℝ) : ℂ :=
  Gamma (∑ i, b i) * regDirichletDensity b u
def regDirichletIntegral (b : ι → ℂ) (f : (ι → ℝ) → ℂ) : ℂ :=
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, regDirichletDensity b u * f u
    ∂stdSimplexMeasure
def complexDirichletIntegral (b : ι → ℂ) (f : (ι → ℝ) → ℂ) : ℂ :=
  ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, complexDirichletDensity b u * f u ∂stdSimplexMeasure
end ProbabilityTheory
end ComplexDirichlet


