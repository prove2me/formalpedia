-- Prove2me | Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
-- name    : StdSimplexMeasure_Radial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:42:29.936517+00:00
-- url     : https://prove2.me/theorems/38ee9959-57e2-5fb8-bfa4-afb39ab913c2
-- title:
--   Radial
-- statement:
--   Definitions and structural lemmas for Radial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Radial.lean

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Group.LIntegral
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical
namespace MeasureTheory
variable {ι : Type*} [Fintype ι]
end MeasureTheory
end


