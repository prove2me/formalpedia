-- Prove2me | Definitions.hex_a1.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VertEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VertEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:37:23.013599+00:00
-- url     : https://prove2.me/theorems/a15d819c-ea11-56f3-bc7e-ee10284e8e20
-- title:
--   Vert Eq
-- statement:
--   Definitions and structural lemmas for Vert Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VertEq.lean

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_ff.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoheightEqOneOfDimClosure
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_25.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepClassDecompositionStatement
import Definitions.hex_9a.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_O1ClassPullbackNaturalityStatement
import Definitions.hex_d4.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericPointNonvanishingCoordinateSectionStatement
import Definitions.hex_be.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinateDivisorMultiplicitySumStatement
import Definitions.hex_89.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerCharacteristicDimensionZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsRelevant IsMultiProjPrime divSupp multAt geoNum charOf)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ GlobalTheory GlobalTheory.ProjBlowup
namespace GlobalTheory.CompanionTheory.MixZ.Vert
end GlobalTheory.CompanionTheory.MixZ.Vert


