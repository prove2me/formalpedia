-- Prove2me | Definitions.hex_aa.hex_03.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GramDeterminantUnitModP
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GramDeterminantUnitModP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:09.119235+00:00
-- url     : https://prove2.me/theorems/aa03605f-7506-599f-8f85-4b7b1a899940
-- title:
--   Gram Determinant Unit Mod P
-- statement:
--   Definitions and structural lemmas for Gram Determinant Unit Mod P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/GramDeterminantUnitModP.lean

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_9b.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DualIntegralLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.Xgn.GramDeterminantUnit
open NumberField GlobalTheory.CompanionTheory.Ar
end PositivityTheory.Xgn.GramDeterminantUnit
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT


