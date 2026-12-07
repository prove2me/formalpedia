-- Prove2me | Definitions.hex_ee.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArithmeticVarietyGenericallyEtaleCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArithmeticVarietyGenericallyEtaleCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:47:00.894817+00:00
-- url     : https://prove2.me/theorems/ee90be27-e236-569b-9cb1-274eeae309b9
-- title:
--   Arithmetic Variety Generically Etale Coordinates
-- statement:
--   Definitions and structural lemmas for Arithmetic Variety Generically Etale Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArithmeticVarietyGenericallyEtaleCoordinates.lean

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinateNearGenericPoint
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
namespace GlobalTheory.CompanionTheory.MixZ.GenericCoords
end GlobalTheory.CompanionTheory.MixZ.GenericCoords


