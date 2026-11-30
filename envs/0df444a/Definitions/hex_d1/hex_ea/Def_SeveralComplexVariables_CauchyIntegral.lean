-- Prove2me | Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
-- name    : SeveralComplexVariables_CauchyIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:03:58.498409+00:00
-- url     : https://prove2.me/theorems/d1eac85b-0b05-5df6-8d8c-b42159eec5f8
-- title:
--   Cauchy Integral
-- statement:
--   Definitions and structural lemmas for Cauchy Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end SeveralComplexVariables
end


