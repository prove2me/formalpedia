-- Prove2me | Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
-- name    : UnitaryProducts_Corrector_FrameOperator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:06:11.545+00:00
-- url     : https://prove2.me/theorems/809e91ab-1edf-5b51-afcf-3d60771acfa6
-- title:
--   Frame Operator
-- statement:
--   Definitions and structural lemmas for Frame Operator, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
namespace UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
def frameBound (w : ℝ) : ℝ := ∑' n : ℕ, frameCoeff n * w ^ n
def frameLip (w : ℝ) : ℝ := ∑' n : ℕ, frameCoeff n * n * w ^ (n - 1)
def positiveFrameSeries (a : A) : A := ∑' n : ℕ, (frameCoeff n : ℂ) • a ^ n
end UnitaryProducts.Corrector
namespace UnitaryProducts
open UnitaryProducts.Corrector Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def frameOp (h D : 𝕄) : 𝕄 := positiveFrameSeries (adL h) D
end UnitaryProducts


