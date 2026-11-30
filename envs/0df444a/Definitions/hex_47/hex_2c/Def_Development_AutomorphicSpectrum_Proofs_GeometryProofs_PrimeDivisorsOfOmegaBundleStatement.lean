-- Prove2me | Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeDivisorsOfOmegaBundleStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeDivisorsOfOmegaBundleStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:52:37.493351+00:00
-- url     : https://prove2.me/theorems/472c7c00-598d-5139-8aae-70ceaece9170
-- title:
--   Prime Divisors Of Omega Bundle Statement
-- statement:
--   Definitions and structural lemmas for Prime Divisors Of Omega Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeDivisorsOfOmegaBundleStatement.lean

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeDivisorsOfOmegaBundle
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)


