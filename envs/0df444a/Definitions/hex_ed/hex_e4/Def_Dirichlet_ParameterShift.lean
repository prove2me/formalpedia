-- Prove2me | Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
-- name    : Dirichlet_ParameterShift
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:08:23.94498+00:00
-- url     : https://prove2.me/theorems/ede4359e-b329-51d1-affd-e35327db7d4f
-- title:
--   Parameter Shift
-- statement:
--   Definitions and structural lemmas for Parameter Shift, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def addDirichletUnit (b : ι → ℂ) (i : ι) : ι → ℂ :=
  Function.update b i (b i + 1)
end DirichletTransform


