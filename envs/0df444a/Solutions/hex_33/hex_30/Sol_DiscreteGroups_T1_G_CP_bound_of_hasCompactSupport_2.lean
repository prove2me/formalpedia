-- Prove2me | solution 2 for DiscreteGroups.T1.G.CP.bound_of_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:11.097987+00:00
-- url     : https://prove2.me/submissions/23deffb8-962b-4393-8c07-6346ca0fd2aa

import Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
import Theorems.hex_03.hex_0a.Thm_GlobalTheory_StepData_TypeDatum_isCompact
import Theorems.hex_05.hex_91.Thm_GlobalTheory_TruncKer_WittFrame_IsGood_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∃ R0 : ℝ, ∀ s, u s ≠ 0 → |s| ≤ R0 := by
  obtain ⟨R0, hR0'⟩ := (hus.isCompact.isBounded).subset_closedBall 0
  refine ⟨R0, fun s hs => ?_⟩
  have h := hR0' (subset_tsupport u hs)
  rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
end DiscreteGroups.T1.G.CP
