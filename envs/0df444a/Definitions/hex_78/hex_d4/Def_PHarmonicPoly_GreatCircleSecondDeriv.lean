-- Prove2me | Definitions.hex_78.hex_d4.Def_PHarmonicPoly_GreatCircleSecondDeriv
-- name    : PHarmonicPoly_GreatCircleSecondDeriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-25T00:31:56.298869+00:00
-- url     : https://prove2.me/theorems/78d40205-8799-4d21-86e4-97f3aa1403e3
-- title:
--   Great Circle Second Deriv
-- statement:
--   Definitions and structural lemmas for Great Circle Second Deriv, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/GreatCircleSecondDeriv.lean

module
public import Definitions.hex_b6.hex_9d.Def_PHarmonicPoly_MvPolyHessian
public import Definitions.hex_31.hex_c5.Def_PHarmonicPoly_MvPolyFDerivEuclidean
public import Theorems.hex_3c.hex_d0.Thm_MvPolyFDerivEuclidean
public import Theorems.hex_32.hex_90.Thm_MvPolyHessian

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial


