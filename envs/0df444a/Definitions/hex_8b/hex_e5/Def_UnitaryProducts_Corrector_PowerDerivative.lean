-- Prove2me | Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
-- name    : UnitaryProducts_Corrector_PowerDerivative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:05:23.239285+00:00
-- url     : https://prove2.me/theorems/8be5a32f-46c5-5add-9f52-975f43e92b93
-- title:
--   Power Derivative
-- statement:
--   Definitions and structural lemmas for Power Derivative, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerDerivative.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
def cubicPowDerivative (a b : A) (n : ℕ) : A :=
  ∑ j ∈ Finset.range n, a ^ (n - 1 - j) * b * a ^ j
end UnitaryProducts.Corrector


