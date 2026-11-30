-- Prove2me | Definitions.hex_e2.hex_57.Def_PHarmonicPoly_MainTheorem
-- name    : PHarmonicPoly_MainTheorem
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-25T02:02:13.653242+00:00
-- url     : https://prove2.me/theorems/e2575eda-6c24-50cc-b87a-c3d76918cd04
-- title:
--   Main Theorem
-- statement:
--   Definitions and structural lemmas for Main Theorem, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/MainTheorem.lean

module
public import Definitions.hex_c2.hex_fd.Def_PHarmonicPoly_HomogeneousCase
public import Definitions.hex_a0.hex_8a.Def_PHarmonicPoly_TopComponent
public import Definitions.hex_cc.hex_94.Def_PHarmonicPoly_TopComponentNeZero
public import Definitions.hex_7b.hex_8e.Def_PHarmonicPoly_AffineOfTotalDegreeLeOne
public import Definitions.hex_ab.hex_71.Def_PHarmonicPoly_EpOpEvalPoly
public import Theorems.hex_a2.hex_de.Thm_AffineOfTotalDegreeLeOne
public import Theorems.hex_46.hex_58.Thm_EpOpEvalPoly
public import Theorems.hex_e6.hex_55.Thm_HomogeneousCase
public import Theorems.hex_ba.hex_6b.Thm_TopComponent
public import Theorems.hex_be.hex_0c.Thm_TopComponentNeZero

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial


