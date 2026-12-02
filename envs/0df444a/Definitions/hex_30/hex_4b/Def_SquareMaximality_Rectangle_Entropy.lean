-- Prove2me | Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
-- name    : SquareMaximality_Rectangle_Entropy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:02:47.037153+00:00
-- url     : https://prove2.me/theorems/304bee65-fe51-5124-8eb5-13a2c64109f6
-- title:
--   Entropy
-- statement:
--   Definitions and structural lemmas for Entropy, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid
noncomputable def parameterKernel (u θ : ℝ) : ℝ :=
  Real.sin θ / Real.sqrt (1 + (u * Real.sin θ) ^ 2)
noncomputable def rationalKernel (u v : ℝ) : ℝ :=
  1 / (1 + (u * v) ^ 2)
noncomputable def catalanIntegralTerm (n : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * u ^ (2 * n) / ((2 * n + 1 : ℕ) : ℝ)
end SquareMaximality.Rectangle.Entropy


