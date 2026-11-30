-- Prove2me | Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
-- name    : Carlson_TwoVariable_QuadraticContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:04:28.914797+00:00
-- url     : https://prove2.me/theorems/cf7ae8de-9605-5956-9bb4-d41b4024a3ae
-- title:
--   Quadratic Continuation
-- statement:
--   Definitions and structural lemmas for Quadratic Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticContinuation.lean

module
public import Definitions.hex_7a.hex_a6.Def_Carlson_TwoVariable_Quadratic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
def quadraticGammaRatio (β : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - 2 * β) * (Real.sqrt Real.pi : ℂ) * (Gamma β)⁻¹
end DirichletTransform.TwoVariable
end


