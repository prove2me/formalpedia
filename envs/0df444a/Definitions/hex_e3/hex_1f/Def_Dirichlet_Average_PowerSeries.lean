-- Prove2me | Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
-- name    : Dirichlet_Average_PowerSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:48:38.935771+00:00
-- url     : https://prove2.me/theorems/e31f931a-4605-44f4-9e54-e0d1ed1eb7c4
-- title:
--   Power Series
-- statement:
--   Definitions and structural lemmas for Power Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/PowerSeries.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonPowerSeries
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonPowerSeries


