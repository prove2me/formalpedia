-- Prove2me | Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
-- name    : Carlson_RPolynomial_Generating
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:49:39.317526+00:00
-- url     : https://prove2.me/theorems/f2d433ec-5403-53ef-8ef6-0d76abe13514
-- title:
--   Generating
-- statement:
--   Definitions and structural lemmas for Generating, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
@[expose] public section
noncomputable section CarlsonRPolynomial
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonGeneratingCoeff (s : Finset ι) (b z : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ piAntidiag s n,
    (Nat.multinomial s m : ℂ) *
      (∏ i ∈ s, z i ^ m i) *
      (∏ i ∈ s, (ascPochhammer ℂ (m i)).eval (b i))
def carlsonRGeneratingKernel (b z : ι → ℂ) (t : ℂ) : ℂ :=
  ∏ i, 1 / (1 - t * z i) ^ (b i)
end DirichletTransform
end CarlsonRPolynomial


