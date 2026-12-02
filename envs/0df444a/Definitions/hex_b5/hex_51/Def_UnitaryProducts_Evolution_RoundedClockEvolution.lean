-- Prove2me | Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
-- name    : UnitaryProducts_Evolution_RoundedClockEvolution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:25:54.312213+00:00
-- url     : https://prove2.me/theorems/b5518afc-a407-5e23-9713-8181be0cf741
-- title:
--   Rounded Clock Evolution
-- statement:
--   Definitions and structural lemmas for Rounded Clock Evolution, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def roundedClockDuration (T : ℝ) (N j : ℕ) : ℝ :=
  if j = 0 ∨ j = N then T/(2*N) else T/N
end UnitaryProducts.Paper


