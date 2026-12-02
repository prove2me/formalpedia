-- Prove2me | Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
-- name    : UnitaryProducts_Corrector_PartialFractions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:02:26.227864+00:00
-- url     : https://prove2.me/theorems/e11cef65-97ae-5ef1-b408-ece9ddc335fd
-- title:
--   Partial Fractions
-- statement:
--   Definitions and structural lemmas for Partial Fractions, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real
open scoped BigOperators
noncomputable section
namespace UnitaryProducts.Corrector
def frameEvenCoeff (k : ℕ) : ℝ :=
  ∑' m : ℕ, 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)
def frameCoeff (n : ℕ) : ℝ :=
  if Even n then frameEvenCoeff (n / 2) else 0
def centerEvenCoeff (k : ℕ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2))
def centerCoeff (n : ℕ) : ℝ := (1 - (1 / 2 : ℝ) ^ (n + 1)) * frameCoeff n
end UnitaryProducts.Corrector


