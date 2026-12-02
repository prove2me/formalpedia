-- Prove2me | Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
-- name    : UnitaryProducts_Comparison_SharpInT
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:13.288402+00:00
-- url     : https://prove2.me/theorems/141f5453-16f7-5716-8a1d-c2eab6bae02a
-- title:
--   Sharp In T
-- statement:
--   Definitions and structural lemmas for Sharp In T, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/SharpInT.lean

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
namespace UnitaryProducts.Paper
def sharpFamily (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := s ^ 2 • Matrix.diagonal ![1, -1]
end UnitaryProducts.Paper
namespace UnitaryProducts.Prose
open UnitaryProducts.Paper
end UnitaryProducts.Prose
namespace UnitaryProducts.Paper
open UnitaryProducts.Prose
end UnitaryProducts.Paper


