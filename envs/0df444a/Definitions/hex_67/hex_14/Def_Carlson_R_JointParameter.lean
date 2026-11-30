-- Prove2me | Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
-- name    : Carlson_R_JointParameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:22:28.807928+00:00
-- url     : https://prove2.me/theorems/671487c4-14f4-5a69-bc90-c982b2b0a45f
-- title:
--   Joint Parameter
-- statement:
--   Definitions and structural lemmas for Joint Parameter, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


