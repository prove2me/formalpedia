-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.compactLoweringSpan_kStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:31:22.847701+00:00
-- url     : https://prove2.me/submissions/eb13e895-5075-4267-8ad2-e7f6155511dd

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Theorems.hex_55.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_compactLoweringSpan_diag_stable
import Theorems.hex_aa.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_lowerWord_raise_mem_span
import Theorems.hex_cf.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_low_stable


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
theorem _root_.solution (hE : Formalism.REAL.KRel ε E) {μ : Fin n → ℝ} {y : M} (hy : IsKHWVec ε E μ y) :
    IsKStableSub ε E (kLowSpan ε E y) := by
  intro a b hab
  rcases lt_or_ge a b with h | h
  · have : kLowSpan ε E y ≤ (kLowSpan ε E y).comap (E a b) := by
      refine Submodule.span_le.2 ?_
      rintro x ⟨l, hl, rfl⟩
      exact lowerWord_raise_mem_span hE hy l hl a b h hab
    exact fun x hx => this hx
  · rcases h.lt_or_eq with h | rfl
    · exact kLowSpan_low_stable ⟨h, hab⟩
    · exact compactLoweringSpan_diag_stable hE hy.1 b
end ReciprocityTheory.ChartRestriction.DS.TRGap
