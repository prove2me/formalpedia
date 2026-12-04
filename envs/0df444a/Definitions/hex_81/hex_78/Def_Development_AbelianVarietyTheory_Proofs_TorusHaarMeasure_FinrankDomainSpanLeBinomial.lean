-- Prove2me | Definitions.hex_81.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomial
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomial
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:47:18.246668+00:00
-- url     : https://prove2.me/theorems/817864f1-e7a8-5d84-8b15-c4a0dafc3b7e
-- title:
--   Finrank Domain Span Le Binomial
-- statement:
--   Definitions and structural lemmas for Finrank Domain Span Le Binomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/FinrankDomainSpanLeBinomial.lean

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.UpTie
end GlobalTheory.UpTie


