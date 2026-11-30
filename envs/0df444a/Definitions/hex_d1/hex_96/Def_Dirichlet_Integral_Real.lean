-- Prove2me | Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
-- name    : Dirichlet_Integral_Real
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:41:46.067347+00:00
-- url     : https://prove2.me/theorems/d19608bb-2c9a-51a3-9ded-ec02f7995242
-- title:
--   Real
-- statement:
--   Definitions and structural lemmas for Real, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean

module
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical
@[expose] public section
noncomputable section
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
end ProbabilityTheory
end


