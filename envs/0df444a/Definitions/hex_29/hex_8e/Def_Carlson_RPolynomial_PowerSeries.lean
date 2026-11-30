-- Prove2me | Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
-- name    : Carlson_RPolynomial_PowerSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:49:01.45486+00:00
-- url     : https://prove2.me/theorems/298e2831-d37e-5b37-b88c-249fdc4e5f74
-- title:
--   Power Series
-- statement:
--   Definitions and structural lemmas for Power Series, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/PowerSeries.lean

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def shiftCarlsonVariables (A : ℂ) (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ z i - A
def regCarlsonTaylorSeries (A : ℂ) (a : ℕ → ℂ) (z b : ι → ℂ) : ℂ :=
  ∑' n, a n * regCarlsonR n (fun i ↦ z i - A) b
end DirichletTransform
end


