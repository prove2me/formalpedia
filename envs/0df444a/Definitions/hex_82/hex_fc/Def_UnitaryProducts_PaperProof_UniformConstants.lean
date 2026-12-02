-- Prove2me | Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
-- name    : UnitaryProducts_PaperProof_UniformConstants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:18:08.507154+00:00
-- url     : https://prove2.me/theorems/82fc3822-089c-5c89-aa16-c09f19e4db9b
-- title:
--   Uniform Constants
-- statement:
--   Definitions and structural lemmas for Uniform Constants, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConstants.lean

module
public import Definitions.hex_61.hex_23.Def_UnitaryProducts_PaperProof_ScalarGapLimits
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology
namespace UnitaryProducts.PaperProof
def uniform_c0 (w : ℝ) : ℝ := frameBound w - frameBound (w / 2) / 2
def uniform_c1 (w : ℝ) : ℝ := uniform_c0 w / 4 + 1 / 64
def uniform_linear_coefficient (w : ℝ) : ℝ :=
  2 * uniform_c0 w + 1 / 24 + frameBound w
def walkUniformSecond (w : ℝ) : ℝ := (1 / 24 + frameBound w) * walkLogSlope w
def walkEta (w : ℝ) : ℝ :=
  (1 + walkLogSlope w) / (2 * (π ^ 2 - w ^ 2 / 4) * Real.cos (w / 4))
def walkUniformSquare (w : ℝ) : ℝ :=
  1 / (24 * Real.cos (w / 4) ^ 2) + uniform_c1 w * walkLogSlope w ^ 2 + walkEta w
end UnitaryProducts.PaperProof


