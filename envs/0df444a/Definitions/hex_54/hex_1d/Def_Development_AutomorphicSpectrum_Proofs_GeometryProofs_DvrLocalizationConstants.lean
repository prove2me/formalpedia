-- Prove2me | Definitions.hex_54.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrLocalizationConstants
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrLocalizationConstants
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:56:28.50353+00:00
-- url     : https://prove2.me/theorems/541de70b-3cbc-5cb3-9c01-ec13d233f506
-- title:
--   Dvr Localization Constants
-- statement:
--   Definitions and structural lemmas for Dvr Localization Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DvrLocalizationConstants.lean

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_1c.hex_0f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LatticeChartPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx
end GlobalTheory.CompanionTheory.Ar.Num.FamEx


