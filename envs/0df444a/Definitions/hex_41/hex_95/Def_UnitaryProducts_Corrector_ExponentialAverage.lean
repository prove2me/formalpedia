-- Prove2me | Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
-- name    : UnitaryProducts_Corrector_ExponentialAverage
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:02:26.896168+00:00
-- url     : https://prove2.me/theorems/41959396-ef9c-5d22-b6da-b88dd98f53ff
-- title:
--   Exponential Average
-- statement:
--   Definitions and structural lemmas for Exponential Average, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ExponentialAverage.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
open Real
noncomputable section
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
def phiSeries (a : A) : A := ∑' n : ℕ, ((Nat.factorial (n + 1) : ℂ)⁻¹) • a ^ n
end UnitaryProducts.Corrector


