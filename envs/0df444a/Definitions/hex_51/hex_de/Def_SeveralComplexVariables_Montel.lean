-- Prove2me | Definitions.hex_51.hex_de.Def_SeveralComplexVariables_Montel
-- name    : SeveralComplexVariables_Montel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:19:23.948228+00:00
-- url     : https://prove2.me/theorems/51de944d-d588-43be-aa1b-ff8562c33430
-- title:
--   Montel
-- statement:
--   Definitions and structural lemmas for Montel, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Montel.lean

module
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Complex Filter Function Metric Set
open scoped Classical Topology
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
end SeveralComplexVariables
end


