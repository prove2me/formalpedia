-- Prove2me | Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
-- name    : Carlson_RPolynomial_Transform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:53.99723+00:00
-- url     : https://prove2.me/theorems/23d7ee84-016f-4d50-96bd-1415b1d69bd1
-- title:
--   Transform
-- statement:
--   Definitions and structural lemmas for Transform, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Transform.lean

module
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonRTransformParameters (n : ℕ) (i : ι) (b : ι → ℂ) : ι → ℂ :=
  Function.update b i (1 - (∑ j, b j) - n)
def carlsonRTransformVariables (i : ι) (z : ι → ℂ) : ι → ℂ :=
  fun j => if j = i then z i else z i - z j
end DirichletTransform
end CarlsonRPolynomial


