-- Prove2me | Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
-- name    : SquareMaximality_Rectangle_Product
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:01:11.682758+00:00
-- url     : https://prove2.me/theorems/8350957c-7be5-58d0-8d2f-01997c9cb58a
-- title:
--   Product
-- statement:
--   Definitions and structural lemmas for Product, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace Chebyshev
open Polynomial Polynomial.Chebyshev
end Chebyshev
noncomputable def eigenvalue (a t j k : ℕ) : ℝ :=
  2 * (2 - Real.cos (Real.pi * ((j : ℝ) / (a : ℝ))) -
    Real.cos (Real.pi * ((k : ℝ) / (t : ℝ))))
noncomputable def eigenRowProduct (a t j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range t, eigenvalue a t j k
noncomputable def zeroRowProduct (t : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (t - 1),
    2 * (1 - Real.cos
      (((k : ℝ) + 1) * Real.pi / (t : ℝ)))
noncomputable def fullSpectralTreeProduct (a t : ℕ) : ℝ :=
  ((a : ℝ) * (t : ℝ))⁻¹ * zeroRowProduct t *
    ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j
noncomputable def rectangularSpectralProduct (a t : ℕ) : ℝ :=
  (a : ℝ)⁻¹ * ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j
noncomputable def spectralBase (a : ℕ) : ℝ :=
  Real.log (a : ℝ)⁻¹ +
    ∑ j ∈ Finset.Ico 1 a,
      Real.log (Real.tanh
        (kernel ((j : ℝ) / (a : ℝ)) / 2))
end
end SquareMaximality.Rectangle.Product


