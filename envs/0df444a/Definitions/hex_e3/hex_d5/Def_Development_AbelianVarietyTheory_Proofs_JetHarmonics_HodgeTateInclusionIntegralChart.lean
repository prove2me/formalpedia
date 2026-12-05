-- Prove2me | Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HodgeTateInclusionIntegralChart
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HodgeTateInclusionIntegralChart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:22.827644+00:00
-- url     : https://prove2.me/theorems/e3d51dc2-9095-5c23-b666-9119bb86cec1
-- title:
--   Hodge Tate Inclusion Integral Chart
-- statement:
--   Definitions and structural lemmas for Hodge Tate Inclusion Integral Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HodgeTateInclusionIntegralChart.lean

import Mathlib
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyUniformisedFormalChartAlgebraicPointStatement
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
end GlobalTheory.CharDepth


