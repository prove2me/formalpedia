-- Prove2me | Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
-- name    : UnitaryProducts_Walks_SharpComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:16.064215+00:00
-- url     : https://prove2.me/theorems/5c91f1f3-c31e-5216-96ad-96a1634bef8c
-- title:
--   Sharp Comparison
-- statement:
--   Definitions and structural lemmas for Sharp Comparison, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.Paper
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable [NeZero d]
end UnitaryProducts.Paper
namespace UnitaryProducts.Paper
open UnitaryProducts
def walkFrameSharp (w : ℝ) : ℝ :=
  2*walkLogSlope (w/2)*walkLogSlope w*frameLip w+
    4*(walkLogSlope w)^2*(frameBound w-1/12)/w
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable [NeZero d]
end UnitaryProducts.Paper
namespace UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def walkUnitCoefficientSharp (w : ℝ) : ℝ :=
  (1/8+(frameBound w-frameBound (w/2)/2+1/24)+frameBound w)*(walkLogSlope w)^2+walkFrameSharp w
def walkConstant (ϑ : ℝ) : ℝ :=
  (1/8+(frameBound (2*π-ϑ)-frameBound ((2*π-ϑ)/2)/2+1/24)+frameBound (2*π-ϑ))*
    (walkLogSlope (2*π-ϑ))^2+walkFrameSharp (2*π-ϑ)
end UnitaryProducts.Paper


