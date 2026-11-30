-- Prove2me | Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
-- name    : SeveralComplexVariables_Reindex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:30:53.330366+00:00
-- url     : https://prove2.me/theorems/978aadf2-a2a7-4149-bf97-098937215400
-- title:
--   Reindex
-- statement:
--   Definitions and structural lemmas for Reindex, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Reindex.lean

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Complex Function MeasureTheory Set
open scoped Classical Real
namespace SeveralComplexVariables
variable {ι κ F : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
end SeveralComplexVariables
end


