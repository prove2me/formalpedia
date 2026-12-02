-- Prove2me | Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
-- name    : SquareMaximality_LinearAlgebra_GramCauchyBinet
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:27:04.054624+00:00
-- url     : https://prove2.me/theorems/3444bcd4-7d5d-5ca8-a41c-8fa7dc2bc6f9
-- title:
--   Gram Cauchy Binet
-- statement:
--   Definitions and structural lemmas for Gram Cauchy Binet, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/LinearAlgebra/GramCauchyBinet.lean

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.GramCauchyBinet
open scoped BigOperators Matrix Polynomial
variable {R I E : Type*} [CommRing R]
noncomputable def maximalMinor
    [Fintype I] [Fintype E] [DecidableEq E]
    (B : Matrix I E R) (s : Finset E) : R :=
  if h : Fintype.card s = Fintype.card I then
    Matrix.det (B.submatrix (Fintype.equivOfCardEq h) Subtype.val)
  else
    0
end SquareMaximality.GramCauchyBinet


