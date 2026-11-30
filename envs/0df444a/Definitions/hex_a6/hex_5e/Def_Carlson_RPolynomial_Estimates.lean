-- Prove2me | Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
-- name    : Carlson_RPolynomial_Estimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:49:15.950967+00:00
-- url     : https://prove2.me/theorems/a65ec775-4a95-4444-a877-7a9f04de7cc7
-- title:
--   Estimates
-- statement:
--   Definitions and structural lemmas for Estimates, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Estimates.lean

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory Set
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonRPolynomial


