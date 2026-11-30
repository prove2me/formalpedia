-- Prove2me | Definitions.hex_b6.hex_9d.Def_PHarmonicPoly_MvPolyHessian
-- name    : PHarmonicPoly_MvPolyHessian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-24T15:40:55.087818+00:00
-- url     : https://prove2.me/theorems/b69d6bd5-6c36-4a78-8fea-430796565909
-- title:
--   Mv Poly Hessian
-- statement:
--   Definitions and structural lemmas for Mv Poly Hessian, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/MvPolyHessian.lean

module
public import Definitions.hex_f6.hex_26.Def_PHarmonicPoly_MvPolyGradient
public import Definitions.hex_31.hex_c5.Def_PHarmonicPoly_MvPolyFDerivEuclidean
public import Theorems.hex_3c.hex_d0.Thm_MvPolyFDerivEuclidean
public import Theorems.hex_76.hex_02.Thm_MvPolyGradient

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial


