-- Prove2me | Definitions.hex_26.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeight
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeHeight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:27:53.54627+00:00
-- url     : https://prove2.me/theorems/26117358-673a-5ffc-86b0-a4bd27cfb7f0
-- title:
--   Arith Variety Hodge Prime Height
-- statement:
--   Definitions and structural lemmas for Arith Variety Hodge Prime Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeHeight.lean

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_98.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HTChartExistsHoldsStatement
import Definitions.hex_f1.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeTorsionStatement
import Definitions.hex_8c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelActionSubalgebraStatement
import Definitions.hex_9a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticeBaseChangeStatement
import Definitions.hex_21.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionInjectiveSubalgebraStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.PackEx
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.PackEx


