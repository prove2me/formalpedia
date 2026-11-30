-- Prove2me | Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
-- name    : Dirichlet_Average_Associated_Relations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:55.941705+00:00
-- url     : https://prove2.me/theorems/f95ed516-feda-4cea-979b-b6093f5e808a
-- title:
--   Relations
-- statement:
--   Definitions and structural lemmas for Relations, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Relations.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


