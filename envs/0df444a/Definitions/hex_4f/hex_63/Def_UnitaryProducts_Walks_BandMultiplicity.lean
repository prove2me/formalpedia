-- Prove2me | Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
-- name    : UnitaryProducts_Walks_BandMultiplicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:26:25.857157+00:00
-- url     : https://prove2.me/theorems/4f63e031-67d9-5e75-8e93-8ef042617483
-- title:
--   Band Multiplicity
-- statement:
--   Definitions and structural lemmas for Band Multiplicity, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def spectrumAvoidsOpenArc (W : ℝ → 𝕄) (ϑ : ℝ) (a : ℝ → ℝ) : Prop :=
  0 < ϑ ∧ ContinuousOn a (Icc (0 : ℝ) 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo (a s+2*π-ϑ) (a s+2 * π),
      Complex.exp (-I*(θ:ℂ)) ∉ spectrum ℂ (W s)
end UnitaryProducts.Paper


