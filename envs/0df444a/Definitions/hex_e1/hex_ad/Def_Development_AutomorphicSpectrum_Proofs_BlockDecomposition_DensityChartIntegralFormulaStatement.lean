-- Prove2me | Definitions.hex_e1.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityChartIntegralFormulaStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityChartIntegralFormulaStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:39:15.003553+00:00
-- url     : https://prove2.me/theorems/e1ad4b0c-6d6a-55fd-ba2d-92aba8964797
-- title:
--   Density Chart Integral Formula Statement
-- statement:
--   Definitions and structural lemmas for Density Chart Integral Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityChartIntegralFormulaStatement.lean

import Mathlib
import Definitions.hex_0b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityChartIntegralFormula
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


