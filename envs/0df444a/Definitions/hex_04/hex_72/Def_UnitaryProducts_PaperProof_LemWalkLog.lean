-- Prove2me | Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
-- name    : UnitaryProducts_PaperProof_LemWalkLog
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:21:13.618972+00:00
-- url     : https://prove2.me/theorems/04724742-9ec1-5d8f-af7d-cb823381cdac
-- title:
--   Lem Walk Log
-- statement:
--   Definitions and structural lemmas for Lem Walk Log, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def finiteSpectralProjector (U : 𝕄) (z : ℂ) : 𝕄 :=
  cfc (fun ζ : ℂ ↦ if ζ = z then 1 else 0) U
end UnitaryProducts.PaperProof


