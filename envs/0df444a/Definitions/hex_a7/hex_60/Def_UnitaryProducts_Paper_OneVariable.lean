-- Prove2me | Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
-- name    : UnitaryProducts_Paper_OneVariable
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:15:57.537082+00:00
-- url     : https://prove2.me/theorems/a7607d02-b294-5a4f-adce-72f31aebe45f
-- title:
--   One Variable
-- statement:
--   Definitions and structural lemmas for One Variable, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/OneVariable.lean

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal Pointwise
open Complex Set MeasureTheory Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def midpointProductOver (A : ℝ → 𝕄) (T : ℝ) (n : ℕ) (s : ℕ → ℝ) : 𝕄 :=
  midpointProduct (fun x ↦ T • A x) n s
end UnitaryProducts.Paper
private theorem _p2m_realize_eqns_UnitaryProducts_Paper_OneVariable : True := by
  have _ := @UnitaryProducts.Paper.levelFunctionData.eq_1
  have _ := @UnitaryProducts.Paper.truncation.eq_1
  have _ := @UnitaryProducts.Paper.variationCheckpoints.eq_1
  trivial


