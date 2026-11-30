-- Prove2me | Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
-- name    : Carlson_L_Continuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:29:18.177469+00:00
-- url     : https://prove2.me/theorems/b738ce43-4799-5d5b-a880-74aea2157575
-- title:
--   Continuation
-- statement:
--   Definitions and structural lemmas for Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def regCarlsonLContinued (t : ℂ) (z : ι → ℂ) (hz : z ∈ carlsonRVariableDomain)
    (b : ι → ℂ) : ℂ := deriv (fun s => regCarlsonRContinued s z hz b) t
def carlsonLContinued (t : ℂ) (z : ι → ℂ) (hz : z ∈ carlsonRVariableDomain)
    (b : ι → ℂ) : ℂ := Gamma (∑ i, b i) * regCarlsonLContinued t z hz b
end DirichletTransform
end


