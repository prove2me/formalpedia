-- Prove2me | Definitions.hex_c1.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFree
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:51:49.630473+00:00
-- url     : https://prove2.me/theorems/c140a350-c4db-5d00-8386-eb42c96a2811
-- title:
--   Hermitian Pairing Torsion Free
-- statement:
--   Definitions and structural lemmas for Hermitian Pairing Torsion Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HermitianPairingTorsionFree.lean

import Mathlib
import Definitions.hex_aa.hex_03.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_GramDeterminantUnitModP
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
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


