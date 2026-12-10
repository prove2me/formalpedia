-- Prove2me | Definitions.hex_c2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T12:55:14.398237+00:00
-- url     : https://prove2.me/theorems/c215edf1-8cfa-5b12-b8fb-76ddfffc0dd8
-- title:
--   Lower Rank Cusp Forms Det Weight One Component
-- statement:
--   Definitions and structural lemmas for Lower Rank Cusp Forms Det Weight One Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerRankCuspFormsDetWeightOneComponent.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_94.hex_62.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_IndCount
import Definitions.hex_c0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_JetsPf
import Definitions.hex_21.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LoweredWeightInterpolationAtPointsStatement
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMonomialProductsLinearIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn


