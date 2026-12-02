-- Prove2me | Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
-- name    : UnitaryProducts_Corrector_FrameMultiplier
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:41.434711+00:00
-- url     : https://prove2.me/theorems/d7e6516a-72f3-5ff3-8730-9f1896780ead
-- title:
--   Frame Multiplier
-- statement:
--   Definitions and structural lemmas for Frame Multiplier, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameMultiplier.lean

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
namespace UnitaryProducts.Corrector
def frameMult (x : ℝ) : ℝ :=
  if x = 0 then 1 / 12 else (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2
end UnitaryProducts.Corrector
namespace UnitaryProducts
open UnitaryProducts.Corrector Complex Matrix Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def entryCLM (a b : Fin d) : 𝕄 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ a b)
namespace Paper.UnitStepsProse
end Paper.UnitStepsProse
namespace Prose
end Prose
end UnitaryProducts


