-- Prove2me | Definitions.hex_f5.hex_9f.Def_Carlson_TwoVariable_L_Associated
-- name    : Carlson_TwoVariable_L_Associated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:09:42.387851+00:00
-- url     : https://prove2.me/theorems/f59f8916-4392-5a06-8d0e-ceaf0bc10bb3
-- title:
--   Associated
-- statement:
--   Definitions and structural lemmas for Associated, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Associated.lean

module
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


