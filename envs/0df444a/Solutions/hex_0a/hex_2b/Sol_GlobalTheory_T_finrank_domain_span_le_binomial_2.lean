-- Prove2me | solution 2 for GlobalTheory.T.finrank_domain_span_le_binomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:03:08.574581+00:00
-- url     : https://prove2.me/submissions/50cc684a-ccd0-4b13-bfcf-e85c42e42eb4

import Mathlib
import Definitions.hex_81.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomial
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_3b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinrankDomainSpanLeBinomialStatement
import Theorems.hex_83.hex_f3.Thm_GlobalTheory_UpTie_finrank_domSpan_le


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa), FiniteDimensional ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) ∧ Module.finrank ℂ (domSpan X (X.SS (Xa.Fp + Xa.T • Xa.L))) ≤ Fl.δ * (Xa.T + 2 * nd X + 6).choose (nd X) := by
  first | exact @GlobalTheory.UpTie.finrank_domSpan_le | exact GlobalTheory.UpTie.finrank_domSpan_le | (intros; apply GlobalTheory.UpTie.finrank_domSpan_le <;> assumption)
end _root_.GlobalTheory.T
