-- Prove2me | Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
-- name    : UnitaryProducts_Evolution_PiecewiseDressedComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:39.047064+00:00
-- url     : https://prove2.me/theorems/5e20df4d-9f85-521a-a810-b98abdef6788
-- title:
--   Piecewise Dressed Comparison
-- statement:
--   Definitions and structural lemmas for Piecewise Dressed Comparison, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PiecewiseDressedComparison.lean

module
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts.Dressed
open Real Set MeasureTheory
end UnitaryProducts.Dressed
namespace UnitaryProducts.Paper
namespace UnitStepsProse
open Set Real MeasureTheory
end UnitStepsProse
end UnitaryProducts.Paper
namespace UnitaryProducts.Dressed
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory UnitaryProducts UnitaryProducts.Corrector Real
noncomputable section
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def cellPrimitive (h D : 𝕄) (t : ℝ) : 𝕄 :=
  ∫ s in (0 : ℝ)..t, (s-1/2) • (evol h (-s) * D * evol h s)
def frameExtension (h D Ybar : 𝕄) (s : ℝ) : 𝕄 :=
  evol h s * (Ybar + cellPrimitive h D s) * evol h (-s)
end
end UnitaryProducts.Dressed


