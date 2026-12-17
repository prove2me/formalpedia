-- Prove2me | Definitions.hex_29.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductionSymmetricFirstTwoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductionSymmetricFirstTwoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:49.208007+00:00
-- url     : https://prove2.me/theorems/2962208e-a563-5f5a-afb8-6204f4d3e5c5
-- title:
--   Mixed Height Induction Symmetric First Two Statement
-- statement:
--   Definitions and structural lemmas for Mixed Height Induction Symmetric First Two Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightInductionSymmetricFirstTwoStatement.lean

import Mathlib
import Definitions.hex_90.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductionSymmetricFirstTwo
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


