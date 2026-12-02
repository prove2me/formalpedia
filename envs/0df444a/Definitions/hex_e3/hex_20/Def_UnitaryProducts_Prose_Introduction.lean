-- Prove2me | Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
-- name    : UnitaryProducts_Prose_Introduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:16:23.417297+00:00
-- url     : https://prove2.me/theorems/e320acaa-8893-5b09-bc8f-89715490012d
-- title:
--   Introduction
-- statement:
--   Definitions and structural lemmas for Introduction, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem unit_sample_mem_le {N j : ℕ} (hjN : j ≤ N) :
    (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N),
    div_le_one_of_le₀ (Nat.cast_le.mpr hjN) (Nat.cast_nonneg N)⟩
end UnitaryProducts.Paper


