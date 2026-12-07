-- Prove2me | Definitions.hex_11.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernPartNullSetZeroStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernPartNullSetZeroStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:38:47.449404+00:00
-- url     : https://prove2.me/theorems/11fa1abe-877e-5478-a32a-6e72e19539e8
-- title:
--   Chern Part Null Set Zero Statement
-- statement:
--   Definitions and structural lemmas for Chern Part Null Set Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChernPartNullSetZeroStatement.lean

import Mathlib
import Definitions.hex_5f.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernPartNullSetZero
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


