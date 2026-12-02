-- Prove2me | Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
-- name    : UnitaryProducts_Walks_WalkScalarCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:39:33.570606+00:00
-- url     : https://prove2.me/theorems/5aacf7ca-5370-5f5c-845e-0a90bb2c6fa1
-- title:
--   Walk Scalar Cut
-- statement:
--   Definitions and structural lemmas for Walk Scalar Cut, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/WalkScalarCut.lean

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Set Filter MeasureTheory Topology
open scoped Real
open UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.WalkCut
def complexFrameMult (x : ℂ) : ℂ :=
  if x = 0 then 1 / 12 else (1 - (x / 2) * Complex.cot (x / 2)) / x ^ 2
end UnitaryProducts.WalkCut


