-- Prove2me | Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
-- name    : UnitaryProducts_PaperProof_CenteredDuhamel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:19:59.668393+00:00
-- url     : https://prove2.me/theorems/8325ca71-5e86-5187-b6d6-315f03e65fd3
-- title:
--   Centered Duhamel
-- statement:
--   Definitions and structural lemmas for Centered Duhamel, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredDuhamel.lean

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def centeredSymmetrize (Θ V : 𝕄) : 𝕄 :=
  I • (evol Θ (-1 / 2) * V * evol Θ (-1 / 2))
def centeredDuhamel (Θ Ωd : 𝕄) : 𝕄 :=
  ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), evol Θ (-τ) * Ωd * evol Θ τ
def centeredPrimitive (Ω D : 𝕄) (τ : ℝ) : 𝕄 :=
  ∫ σ in (0 : ℝ)..τ, evol Ω (-σ) * D * evol Ω σ
def centeredRemainder (Ω D : 𝕄) : 𝕄 :=
  -I • ∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), centeredPrimitive Ω D τ
end UnitaryProducts.PaperProof


