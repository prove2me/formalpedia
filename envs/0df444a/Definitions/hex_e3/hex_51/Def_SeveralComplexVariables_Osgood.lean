-- Prove2me | Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
-- name    : SeveralComplexVariables_Osgood
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:01:11.127033+00:00
-- url     : https://prove2.me/theorems/e351d7cd-1b1e-4695-b0c1-e094a122a8e2
-- title:
--   Osgood
-- statement:
--   Definitions and structural lemmas for Osgood, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Osgood.lean

module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end SeveralComplexVariables
end


