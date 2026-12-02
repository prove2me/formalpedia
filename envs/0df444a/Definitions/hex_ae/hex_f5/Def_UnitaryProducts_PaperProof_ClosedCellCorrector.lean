-- Prove2me | Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
-- name    : UnitaryProducts_PaperProof_ClosedCellCorrector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:17:24.950664+00:00
-- url     : https://prove2.me/theorems/aef5f45a-41ea-5e83-a429-8c946d9c35e2
-- title:
--   Closed Cell Corrector
-- statement:
--   Definitions and structural lemmas for Closed Cell Corrector, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellCorrector.lean

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def closedCellMultiplier (τ x : ℝ) : ℂ :=
  if x = 0 then (τ : ℂ)^2 / 2 - 1 / 24 else
    (1 - I * τ * x) / (x : ℂ)^2 -
      Complex.exp (-(I * τ * x)) / (2 * x * Real.sin (x / 2))
def cellConstant (x : ℝ) : ℝ :=
  if x = 0 then 1 / 24 else 1 / (2 * x * Real.sin (x / 2)) - 1 / x ^ 2
end UnitaryProducts.PaperProof


