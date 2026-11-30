-- Prove2me | Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
-- name    : Dirichlet_IntegrationByParts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:08:04.202435+00:00
-- url     : https://prove2.me/theorems/268801a7-e81c-4606-8ba0-31a66ca6eec4
-- title:
--   Integration By Parts
-- statement:
--   Definitions and structural lemmas for Integration By Parts, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/IntegrationByParts.lean

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def dirichletChartDensity (i : ι) (b : ι → ℂ)
    (x : {j : ι // j ≠ i} → ℝ) : ℂ :=
  ∏ j, positiveGammaPower (b j) (stdSimplexCoordMap i x j)
end DirichletTransform


