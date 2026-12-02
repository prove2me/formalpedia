-- Prove2me | Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
-- name    : SquareMaximality_Rectangle_SharpTrapezoid
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:06:57.997244+00:00
-- url     : https://prove2.me/theorems/fd3a2fdf-bb55-573d-bf67-bd1f2c745529
-- title:
--   Sharp Trapezoid
-- statement:
--   Definitions and structural lemmas for Sharp Trapezoid, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace Chebyshev
open Polynomial Polynomial.Chebyshev
end Chebyshev
noncomputable def halfGridLogSum (n : ℕ) (z : ℝ) : ℝ :=
  (Real.log (Real.cosh z - 1) + Real.log (Real.cosh z + 1)) / 2 +
    ∑ k ∈ Finset.range n,
      Real.log (Real.cosh z -
        Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)))
noncomputable def potential (x y : ℝ) : ℝ :=
  Real.log (2 - Real.cos (Real.pi * x) - Real.cos (Real.pi * y))
noncomputable def gridPotentialSum (a : ℕ) (y : ℝ) : ℝ :=
  (potential 0 y + potential 1 y) / 2 +
    ∑ k ∈ Finset.range (a - 1),
      potential (((k : ℝ) + 1) / (a : ℝ)) y
noncomputable def gridKernelSum (a : ℕ) : ℝ :=
  (kernel 0 + kernel 1) / 2 +
    ∑ k ∈ Finset.range (a - 1),
      kernel (((k : ℝ) + 1) / (a : ℝ))
end SquareMaximality.Rectangle.SharpTrapezoid


