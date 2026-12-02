-- Prove2me | Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
-- name    : UnitaryProducts_PaperProof_RotatingFrame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:19:35.336881+00:00
-- url     : https://prove2.me/theorems/a6098839-a112-540d-8deb-9ea36a840ad8
-- title:
--   Rotating Frame
-- statement:
--   Definitions and structural lemmas for Rotating Frame, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def frameIntegrand (K G V : ℝ → 𝕄) (t : ℝ) : 𝕄 :=
  star (V t) * (K t - G t) * V t
def frameIntegral (K G V : ℝ → 𝕄) (a t : ℝ) : 𝕄 :=
  ∫ u in a..t, frameIntegrand K G V u
end UnitaryProducts.PaperProof


