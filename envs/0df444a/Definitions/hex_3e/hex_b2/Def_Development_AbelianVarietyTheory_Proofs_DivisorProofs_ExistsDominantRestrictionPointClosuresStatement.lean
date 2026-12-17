-- Prove2me | Definitions.hex_3e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantRestrictionPointClosuresStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantRestrictionPointClosuresStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:58:28.236521+00:00
-- url     : https://prove2.me/theorems/3eb216c0-f536-54e2-9d3a-62e064e505ef
-- title:
--   Exists Dominant Restriction Point Closures Statement
-- statement:
--   Definitions and structural lemmas for Exists Dominant Restriction Point Closures Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDominantRestrictionPointClosuresStatement.lean

import Mathlib
import Definitions.hex_ec.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominantRestrictionPointClosures
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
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


