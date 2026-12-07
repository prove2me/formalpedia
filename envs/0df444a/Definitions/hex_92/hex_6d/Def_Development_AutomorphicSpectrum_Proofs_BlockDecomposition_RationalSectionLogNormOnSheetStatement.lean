-- Prove2me | Definitions.hex_92.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalSectionLogNormOnSheetStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalSectionLogNormOnSheetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:39:21.495823+00:00
-- url     : https://prove2.me/theorems/926d640f-1bf4-56ea-ad5a-800a45a3b266
-- title:
--   Rational Section Log Norm On Sheet Statement
-- statement:
--   Definitions and structural lemmas for Rational Section Log Norm On Sheet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalSectionLogNormOnSheetStatement.lean

import Mathlib
import Definitions.hex_d8.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalSectionLogNormOnSheet
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)


