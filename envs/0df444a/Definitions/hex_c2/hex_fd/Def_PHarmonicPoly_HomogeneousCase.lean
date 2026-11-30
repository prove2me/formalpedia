-- Prove2me | Definitions.hex_c2.hex_fd.Def_PHarmonicPoly_HomogeneousCase
-- name    : PHarmonicPoly_HomogeneousCase
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-25T01:39:24.79992+00:00
-- url     : https://prove2.me/theorems/c2fdb02e-58bb-4953-a9c4-5e542ed7c04d
-- title:
--   Homogeneous Case
-- statement:
--   Definitions and structural lemmas for Homogeneous Case, from na0b (na0b/pharmonicpoly-lean; see pinned Apache-2.0 LICENSE)'s pinned Affineness of p-harmonic polynomials in n-dimensional Euclidean space development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/HomogeneousCase.lean

module
public import Definitions.hex_17.hex_96.Def_PHarmonicPoly_PolarInequality
public import Definitions.hex_68.hex_de.Def_PHarmonicPoly_PolarContradiction
public import Definitions.hex_07.hex_9f.Def_PHarmonicPoly_SphereMaxNormalize
public import Definitions.hex_ec.hex_a6.Def_PHarmonicPoly_LatitudeMaximizer
public import Definitions.hex_fb.hex_97.Def_PHarmonicPoly_DeficitAtMax
public import Definitions.hex_80.hex_65.Def_PHarmonicPoly_GreatCircleTrigPoly
public import Definitions.hex_ce.hex_e8.Def_PHarmonicPoly_BernsteinSzegoSecond
public import Definitions.hex_b8.hex_9d.Def_PHarmonicPoly_CotBound
public import Theorems.hex_0a.hex_82.Thm_BernsteinSzegoSecond
public import Theorems.hex_a8.hex_09.Thm_CotBound
public import Theorems.hex_98.hex_34.Thm_DeficitAtMax
public import Theorems.hex_40.hex_9f.Thm_GreatCircleTrigPoly
public import Theorems.hex_82.hex_67.Thm_LatitudeMaximizer
public import Theorems.hex_69.hex_0c.Thm_PolarContradiction
public import Theorems.hex_65.hex_66.Thm_PolarInequality
public import Theorems.hex_17.hex_99.Thm_SphereMaxNormalize

set_option autoImplicit false
@[expose] public section
@[expose] public section
open MvPolynomial Real


