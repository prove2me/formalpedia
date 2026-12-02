-- Prove2me | Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
-- name    : UnitaryProducts_PaperProof_WalkCoefficients
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:39.187999+00:00
-- url     : https://prove2.me/theorems/6a01b0a3-38cc-5df3-b90a-6082d7de5bcd
-- title:
--   Walk Coefficients
-- statement:
--   Definitions and structural lemmas for Walk Coefficients, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkCoefficients.lean

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
namespace UnitaryProducts.PaperProof
def walk_square (w : ℝ) : ℝ :=
  (1 / 24 + frameBound w) / Real.cos (w / 4) ^ 2 +
    uniform_c1 w * walkLogSlope w ^ 2 + 2 * frameLip w * walkLogSlope w +
    (frameBound w - frameBound 0) * walkLogSlope w ^ 2
def walk_leading (w : ℝ) : ℝ :=
  frameBound w / Real.cos (w / 4) ^ 2 +
    frameBound w / 4 * walkLogSlope w ^ 2 +
    2 * frameLip w * walkLogSlope w + frameBound w * walkLogSlope w ^ 2
end UnitaryProducts.PaperProof


