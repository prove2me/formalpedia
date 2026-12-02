-- Prove2me | Definitions.hex_3c.hex_be.Def_UnitaryProducts_PaperProof_IntroTheorems
-- name    : UnitaryProducts_PaperProof_IntroTheorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:40:04.676164+00:00
-- url     : https://prove2.me/theorems/3cbeb550-ee1f-5c88-b781-54b3faa55d96
-- title:
--   Intro Theorems
-- statement:
--   Definitions and structural lemmas for Intro Theorems, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntroTheorems.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Real
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


