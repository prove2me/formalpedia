-- Prove2me | Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
-- name    : Carlson_R_Confluence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:11:50.145048+00:00
-- url     : https://prove2.me/theorems/012b327b-4548-5b5e-8c88-60ecf69d4875
-- title:
--   Confluence
-- statement:
--   Definitions and structural lemmas for Confluence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonConfluentVariables (n : ℕ) (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ 1 + z i / n
end DirichletTransform
end CarlsonR


