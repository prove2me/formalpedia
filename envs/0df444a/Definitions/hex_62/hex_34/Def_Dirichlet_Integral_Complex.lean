-- Prove2me | Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
-- name    : Dirichlet_Integral_Complex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:06:33.037908+00:00
-- url     : https://prove2.me/theorems/62343269-ba80-4a55-b3a9-1c99df049504
-- title:
--   Complex
-- statement:
--   Definitions and structural lemmas for Complex, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
@[expose] public section
noncomputable section
namespace Complex
variable {ι : Type*} [Fintype ι]
end Complex
end


