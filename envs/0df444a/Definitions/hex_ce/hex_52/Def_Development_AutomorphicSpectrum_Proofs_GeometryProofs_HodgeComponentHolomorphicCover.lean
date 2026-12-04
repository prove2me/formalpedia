-- Prove2me | Definitions.hex_ce.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentHolomorphicCover
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentHolomorphicCover
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:28:23.882736+00:00
-- url     : https://prove2.me/theorems/ce523143-802a-5979-9726-7ab1f56f34cd
-- title:
--   Hodge Component Holomorphic Cover
-- statement:
--   Definitions and structural lemmas for Hodge Component Holomorphic Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentHolomorphicCover.lean

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_35.hex_db.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationChartAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
namespace GlobalTheory.CompanionTheory.Ar.QuotUnif
end GlobalTheory.CompanionTheory.Ar.QuotUnif


