-- Prove2me | Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
-- name    : Carlson_L_SlitContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:49:43.082201+00:00
-- url     : https://prove2.me/theorems/57f61f57-8f5c-50aa-a6f6-1d72ea8ee370
-- title:
--   Slit Continuation
-- statement:
--   Definitions and structural lemmas for Slit Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitContinuation.lean

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def regCarlsonLSlit (t : ℂ) (b z : ι → ℂ) : ℂ :=
  deriv (fun s => regCarlsonRSlit s b z) t
def carlsonLSlit (t : ℂ) (b z : ι → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonLSlit t b z
end DirichletTransform


