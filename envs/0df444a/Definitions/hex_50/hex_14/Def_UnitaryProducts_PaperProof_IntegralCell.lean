-- Prove2me | Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
-- name    : UnitaryProducts_PaperProof_IntegralCell
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:19:48.171159+00:00
-- url     : https://prove2.me/theorems/5014a84a-1baa-574c-9d15-b93989014d9c
-- title:
--   Integral Cell
-- statement:
--   Definitions and structural lemmas for Integral Cell, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def integralCellCenter (Ω D : 𝕄) : 𝕄 :=
  -commutatorSeries centerCoeff Ω D
def integralCell (Ω D : 𝕄) (τ : ℝ) : 𝕄 :=
  evol Ω τ * (integralCellCenter Ω D +
    ∫ s in (0 : ℝ)..τ, s • (evol Ω (-s) * D * evol Ω s)) * evol Ω (-τ)
def centeredCorrection (Ω D C : 𝕄) (τ : ℝ) : 𝕄 :=
  evol Ω τ * (C + ∫ s in (0 : ℝ)..τ,
    s • (evol Ω (-s) * D * evol Ω s)) * evol Ω (-τ)
end UnitaryProducts.PaperProof


