-- Prove2me | Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
-- name    : UnitaryProducts_Approximation_JRSComparison
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:24:54.33517+00:00
-- url     : https://prove2.me/theorems/265d488b-a497-55cb-ba23-c1b3dbf20f14
-- title:
--   JRSComparison
-- statement:
--   Definitions and structural lemmas for JRSComparison, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/JRSComparison.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set
namespace UnitaryProducts
noncomputable def jrsFunctional (m : ℝ) (u v g : ℝ → ℝ) : ℝ :=
  m * u 0 / g 0 ^ 2 + m * u 1 / g 1 ^ 2 +
    ∫ s in (0 : ℝ)..1, m * v s / g s ^ 2 + 7 * m * Real.sqrt m * u s ^ 2 / g s ^ 3
end UnitaryProducts


