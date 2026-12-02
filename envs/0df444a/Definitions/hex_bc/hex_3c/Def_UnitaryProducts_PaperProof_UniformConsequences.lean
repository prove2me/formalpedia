-- Prove2me | Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
-- name    : UnitaryProducts_PaperProof_UniformConsequences
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:35:31.849469+00:00
-- url     : https://prove2.me/theorems/bc3c7a9a-b79a-5f04-b828-c6a0d70781b4
-- title:
--   Uniform Consequences
-- statement:
--   Definitions and structural lemmas for Uniform Consequences, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.Paper
def hamiltonianEnergy {d : ℕ} (w L : ℝ)
    (H : ℝ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let Hd := derivWithin H (Icc (0 : ℝ) 1)
  let c₀ := PaperProof.cellConstant w
  let c₁ := c₀ / 4 + 1 / 64
  c₀ * (‖Hd 0‖ + ‖Hd 1‖) + (1 / 24 + frameMult w) * L +
    (c₁ + 2 * deriv frameMult w) * unitSupNorm Hd ^ 2
end UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


