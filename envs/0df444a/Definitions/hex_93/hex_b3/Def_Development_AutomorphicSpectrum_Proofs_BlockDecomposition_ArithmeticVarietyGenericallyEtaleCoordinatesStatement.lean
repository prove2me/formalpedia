-- Prove2me | Definitions.hex_93.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArithmeticVarietyGenericallyEtaleCoordinatesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArithmeticVarietyGenericallyEtaleCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:50:36.19672+00:00
-- url     : https://prove2.me/theorems/93b3a1f1-738a-581c-8aa6-2378907ec0c7
-- title:
--   Arithmetic Variety Generically Etale Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Arithmetic Variety Generically Etale Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArithmeticVarietyGenericallyEtaleCoordinatesStatement.lean

import Mathlib
import Definitions.hex_ee.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArithmeticVarietyGenericallyEtaleCoordinates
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


