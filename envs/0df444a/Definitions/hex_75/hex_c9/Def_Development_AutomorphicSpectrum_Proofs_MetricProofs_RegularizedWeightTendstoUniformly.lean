-- Prove2me | Definitions.hex_75.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformly
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoUniformly
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:14.756291+00:00
-- url     : https://prove2.me/theorems/75c9478a-e38d-5ed7-ab7a-8eee9aaa8126
-- title:
--   Regularized Weight Tendsto Uniformly
-- statement:
--   Definitions and structural lemmas for Regularized Weight Tendsto Uniformly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightTendstoUniformly.lean

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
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
namespace GlobalTheory.CompanionTheory.Ar.Cusp
end GlobalTheory.CompanionTheory.Ar.Cusp


