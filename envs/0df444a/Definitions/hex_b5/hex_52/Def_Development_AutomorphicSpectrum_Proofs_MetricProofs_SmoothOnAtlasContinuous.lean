-- Prove2me | Definitions.hex_b5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnAtlasContinuous
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnAtlasContinuous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:27.449616+00:00
-- url     : https://prove2.me/theorems/b552b4a4-eed0-52ea-8ef0-df2cc55fa7f6
-- title:
--   Smooth On Atlas Continuous
-- statement:
--   Definitions and structural lemmas for Smooth On Atlas Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SmoothOnAtlasContinuous.lean

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
namespace GlobalTheory.CompanionTheory.Ar.AtlasSmooth
end GlobalTheory.CompanionTheory.Ar.AtlasSmooth


