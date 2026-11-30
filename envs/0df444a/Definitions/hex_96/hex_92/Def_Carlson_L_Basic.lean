-- Prove2me | Definitions.hex_96.hex_92.Def_Carlson_L_Basic
-- name    : Carlson_L_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:22:26.19396+00:00
-- url     : https://prove2.me/theorems/96923fd8-b9fe-5864-9445-27d25f596f31
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Basic.lean

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonLKernel (t w : ℂ) : ℂ := w ^ t * log w
def regCarlsonLIntegral (t : ℂ) (b z : ι → ℂ) : ℂ :=
  regCarlsonDirichletAverage b z (carlsonLKernel t)
def carlsonLIntegral (t : ℂ) (b z : ι → ℂ) : ℂ :=
  Gamma (∑ i, b i) * regCarlsonLIntegral t b z
end DirichletTransform
end


