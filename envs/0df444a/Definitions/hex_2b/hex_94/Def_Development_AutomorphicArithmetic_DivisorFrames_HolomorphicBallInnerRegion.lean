-- Prove2me | Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicBallInnerRegion
-- name    : Development_AutomorphicArithmetic_DivisorFrames_HolomorphicBallInnerRegion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:24:11.54648+00:00
-- url     : https://prove2.me/theorems/2b94acc9-8951-58a8-8308-0c57ed994c24
-- title:
--   Holomorphic Ball Inner Region
-- statement:
--   Definitions and structural lemmas for Holomorphic Ball Inner Region, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HolomorphicBallInnerRegion.lean

import Mathlib
import Definitions.hex_c9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder


