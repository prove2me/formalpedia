-- Prove2me | Definitions.hex_60.hex_a7.Def_Dirichlet_Real
-- name    : Dirichlet_Real
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:06:04.472345+00:00
-- url     : https://prove2.me/theorems/60a7ca24-e84b-422b-8540-48e238fc1352
-- title:
--   Real
-- statement:
--   Definitions and structural lemmas for Real, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real.lean

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
@[expose] public section
noncomputable section DirichletDistribution
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
def dirichletPdfReal (b : ι → ℝ) (u : ι → ℝ) : ℝ :=
  (1 / mvRealBeta b) *
    stdSimplexInterior.indicator (fun u ↦ ∏ i, u i ^ (b i - 1)) u
def dirichletPdf (b : ι → ℝ) (u : ι → ℝ) : ENNReal :=
  ENNReal.ofReal (dirichletPdfReal b u)
def dirichletMeasure
    (b : ι → ℝ) : Measure (ι → ℝ) :=
  stdSimplexMeasure.withDensity (dirichletPdf b)
def dirichletMeasureUniform (α : ℝ) : Measure (ι → ℝ) :=
  dirichletMeasure (fun _ => α)
end ProbabilityTheory
namespace DirichletTransform
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end DirichletDistribution


