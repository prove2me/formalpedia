-- Prove2me | Definitions.hex_6e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothWeightPullbackIsPotentialStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothWeightPullbackIsPotentialStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:45.896325+00:00
-- url     : https://prove2.me/theorems/6e9cd369-3a91-5bc0-a496-25efbadcdb3c
-- title:
--   Smooth Weight Pullback Is Potential Statement
-- statement:
--   Definitions and structural lemmas for Smooth Weight Pullback Is Potential Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothWeightPullbackIsPotentialStatement.lean

import Mathlib
import Definitions.hex_35.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothWeightPullbackIsPotential
import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)


