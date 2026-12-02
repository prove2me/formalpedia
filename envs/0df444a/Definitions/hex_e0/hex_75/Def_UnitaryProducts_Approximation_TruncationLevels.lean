-- Prove2me | Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels
-- name    : UnitaryProducts_Approximation_TruncationLevels
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:08:24.005124+00:00
-- url     : https://prove2.me/theorems/e0752ab0-f79a-53eb-a44e-deab67d7ee65
-- title:
--   Truncation Levels
-- statement:
--   Definitions and structural lemmas for Truncation Levels, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/TruncationLevels.lean

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open Set Finset Matrix
noncomputable def scalarEntryMap (f : ℝ → ℝ) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j ↦ ⟨f (A i j).re, f (A i j).im⟩
end UnitaryProducts


