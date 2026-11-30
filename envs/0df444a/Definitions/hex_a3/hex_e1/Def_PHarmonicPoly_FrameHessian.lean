-- Prove2me | Definitions.hex_a3.hex_e1.Def_PHarmonicPoly_FrameHessian
-- name    : PHarmonicPoly_FrameHessian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-25T00:46:23.776342+00:00
-- url     : https://prove2.me/theorems/a3e133ab-a042-4842-8e0c-da74666d292c
-- title:
--   Frame Hessian
-- statement:
--   Definitions and structural lemmas for Frame Hessian, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/FrameHessian.lean

module
public import Definitions.hex_9e.hex_a4.Def_PHarmonicPoly_GradientEuler
public import Definitions.hex_78.hex_d4.Def_PHarmonicPoly_GreatCircleSecondDeriv
public import Definitions.hex_31.hex_c5.Def_PHarmonicPoly_MvPolyFDerivEuclidean
public import Definitions.hex_95.hex_57.Def_PHarmonicPoly_MvPolyGradientInner
public import Theorems.hex_0c.hex_9c.Thm_GradientEuler
public import Theorems.hex_e9.hex_39.Thm_GreatCircleSecondDeriv
public import Theorems.hex_3c.hex_d0.Thm_MvPolyFDerivEuclidean
public import Theorems.hex_a2.hex_9e.Thm_MvPolyGradientInner

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial


