-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:14:07.335054+00:00
-- url     : https://prove2.me/submissions/77e20e41-ddec-4e86-8559-7daea1b0ad9c

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
namespace IsPolyN
theorem _root_.solution {X : Type*} [AddCommGroup X] [Module ℂ X] {F G : ℂ → X} {N : ℕ} (hF : IsPolyN F N)
    (h : ∀ x, F x = G x) : IsPolyN G N := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun x => by beta_reduce; rw [← h x]; exact hc x⟩
end IsPolyN
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
