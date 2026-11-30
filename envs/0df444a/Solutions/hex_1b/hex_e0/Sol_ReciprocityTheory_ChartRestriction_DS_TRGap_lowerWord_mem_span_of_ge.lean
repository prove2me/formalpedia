-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.lowerWord_mem_span_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:35:34.601267+00:00
-- url     : https://prove2.me/submissions/33fb5c33-c635-4220-b0b0-102f85d96a9c

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Theorems.hex_55.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_compactLoweringSpan_diag_stable
import Theorems.hex_cf.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_low_stable
import Theorems.hex_a7.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_lowWord_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hE : Formalism.REAL.KRel ε E) {μ : Fin n → ℝ} {y : M}
    (hy : ∀ a, E a a y = (μ a : ℂ) • y)
    {l : List (Fin n × Fin n)} (hl : ∀ p ∈ l, IsKLow ε p) {a b : Fin n} (hab : b ≤ a)
    (hε : ε a = ε b) : E a b (lowWord E y l) ∈ kLowSpan ε E y := by
  rcases hab.lt_or_eq with h | rfl
  · exact kLowSpan_low_stable (c := a) (d := b) ⟨h, hε⟩ _ (lowWord_mem hl)
  · exact compactLoweringSpan_diag_stable hE hy b _ (lowWord_mem hl)
end ReciprocityTheory.ChartRestriction.DS.TRGap
