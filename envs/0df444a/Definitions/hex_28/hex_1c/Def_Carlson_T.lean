-- Prove2me | Definitions.hex_28.hex_1c.Def_Carlson_T
-- name    : Carlson_T
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:32.749163+00:00
-- url     : https://prove2.me/theorems/281cb4e5-4782-4b7a-b55c-994c07650a23
-- title:
--   T
-- statement:
--   Definitions and structural lemmas for T, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonT
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonTKernel (w : ℂ) : ℂ := exp w⁻¹
def carlsonTVariableDomain : Set (ι → ℂ) :=
  {z | (0 : ℂ) ∉ convexHull ℝ (Set.range z)}
def regCarlsonTIntegral (b z : ι → ℂ) : ℂ :=
  regCarlsonDirichletAverage b z carlsonTKernel
def carlsonTIntegral (b z : ι → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonTIntegral b z
def IsRegCarlsonTContinuation (z : ι → ℂ) (G : (ι → ℂ) → ℂ) : Prop :=
  IsRegCarlsonContinuation carlsonTKernel z G
end DirichletTransform
end CarlsonT


