-- Prove2me | Definitions.hex_d8.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChart
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:50:17.779265+00:00
-- url     : https://prove2.me/theorems/d877ad61-927c-54f2-ac7c-802ddab1be1b
-- title:
--   Frame Domain In Segre Chart
-- statement:
--   Definitions and structural lemmas for Frame Domain In Segre Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameDomainInSegreChart.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric
end GlobalTheory.CompanionTheory.Ar.HodgeMetric


