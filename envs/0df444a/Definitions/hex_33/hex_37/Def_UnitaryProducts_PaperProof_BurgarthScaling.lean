-- Prove2me | Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
-- name    : UnitaryProducts_PaperProof_BurgarthScaling
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:19:04.615547+00:00
-- url     : https://prove2.me/theorems/3337ecda-4f5c-5668-9b3d-4feed2b78804
-- title:
--   Burgarth Scaling
-- statement:
--   Definitions and structural lemmas for Burgarth Scaling, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/BurgarthScaling.lean

module
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


