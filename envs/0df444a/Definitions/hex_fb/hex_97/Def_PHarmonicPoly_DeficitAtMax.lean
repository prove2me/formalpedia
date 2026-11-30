-- Prove2me | Definitions.hex_fb.hex_97.Def_PHarmonicPoly_DeficitAtMax
-- name    : PHarmonicPoly_DeficitAtMax
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-25T01:22:27.750036+00:00
-- url     : https://prove2.me/theorems/fb97341b-dfb7-44ad-9138-fe8348a24da3
-- title:
--   Deficit At Max
-- statement:
--   Definitions and structural lemmas for Deficit At Max, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/DeficitAtMax.lean

module
public import Definitions.hex_61.hex_94.Def_PHarmonicPoly_TraceIdentity
public import Definitions.hex_80.hex_65.Def_PHarmonicPoly_GreatCircleTrigPoly
public import Definitions.hex_78.hex_d4.Def_PHarmonicPoly_GreatCircleSecondDeriv
public import Definitions.hex_e8.hex_c0.Def_PHarmonicPoly_DeficitBound
public import Theorems.hex_9d.hex_0b.Thm_DeficitBound
public import Theorems.hex_e9.hex_39.Thm_GreatCircleSecondDeriv
public import Theorems.hex_40.hex_9f.Thm_GreatCircleTrigPoly
public import Theorems.hex_f2.hex_50.Thm_TraceIdentity

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial


