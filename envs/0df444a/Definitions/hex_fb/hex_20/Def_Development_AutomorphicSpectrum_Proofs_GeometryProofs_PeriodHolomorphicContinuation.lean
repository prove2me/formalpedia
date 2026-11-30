-- Prove2me | Definitions.hex_fb.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuation
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuation
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:11:38.640815+00:00
-- url     : https://prove2.me/theorems/fb20a14a-8d63-4098-95d1-e64dbaf2bf59
-- title:
--   Period Holomorphic Continuation
-- statement:
--   Definitions and structural lemmas for Period Holomorphic Continuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodHolomorphicContinuation.lean

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
namespace GlobalTheory.CompanionTheory.Ar.Flat
end GlobalTheory.CompanionTheory.Ar.Flat


