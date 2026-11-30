-- Prove2me | Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
-- name    : Carlson_TwoVariable_LQuadratic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:55:24.759414+00:00
-- url     : https://prove2.me/theorems/9cc7fc3c-f981-5d0b-9be8-2ded2f17eac2
-- title:
--   LQuadratic
-- statement:
--   Definitions and structural lemmas for LQuadratic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
def regEqualLContinued (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain)
    (β : ℂ) : ℂ :=
  deriv (fun s => regEqualRContinued s x y hz β) t
def equalLContinued (t x y : ℂ) (hz : pair x y ∈ carlsonRVariableDomain) (β : ℂ) : ℂ :=
  Gamma (β + 1 / 2) * regEqualLContinued t x y hz β
def regRParameterTransfer (t u v x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) : ℂ :=
  deriv (fun s => regCarlsonRContinued t (pair x y) hz (pair (u + s) (v - s))) 0
end DirichletTransform.TwoVariable


