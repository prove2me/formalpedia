-- Prove2me | Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
-- name    : Carlson_R_IntegerParameters
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:57:02.84916+00:00
-- url     : https://prove2.me/theorems/09259956-bc51-5ea3-a5bd-72f5dc68b55d
-- title:
--   Integer Parameters
-- statement:
--   Definitions and structural lemmas for Integer Parameters, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end DirichletTransform
end


