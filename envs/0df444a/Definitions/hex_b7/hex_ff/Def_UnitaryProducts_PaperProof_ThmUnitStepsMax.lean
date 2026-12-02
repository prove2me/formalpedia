-- Prove2me | Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
-- name    : UnitaryProducts_PaperProof_ThmUnitStepsMax
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:57.630859+00:00
-- url     : https://prove2.me/theorems/b7ffe548-f9f0-5b0e-b636-347e689e317e
-- title:
--   Thm Unit Steps Max
-- statement:
--   Definitions and structural lemmas for Thm Unit Steps Max, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmUnitStepsMax.lean

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def unitLip {E : Type*} [NormedAddCommGroup E] (F : ℝ → E) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
    s ≠ t ∧ r = ‖F t - F s‖ / |t - s|}
end UnitaryProducts.PaperProof


