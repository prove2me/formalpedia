-- Prove2me | Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
-- name    : UnitaryProducts_PaperProof_FrameUnitSteps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:22:42.245322+00:00
-- url     : https://prove2.me/theorems/51d0404f-d198-5fcc-b55f-553a62b29ed4
-- title:
--   Frame Unit Steps
-- statement:
--   Definitions and structural lemmas for Frame Unit Steps, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/FrameUnitSteps.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def centeredUnitFrameIntegral (H V : ℝ → 𝕄) (T : ℕ) (b t : ℝ) : 𝕄 :=
  ∫ u in 0..t, star (V u) * (H (u / T) - H ((clock u : ℝ) / T)) * V u -
    (b * (u - (clock u : ℝ)) / T) • (1 : 𝕄)
end UnitaryProducts.PaperProof


