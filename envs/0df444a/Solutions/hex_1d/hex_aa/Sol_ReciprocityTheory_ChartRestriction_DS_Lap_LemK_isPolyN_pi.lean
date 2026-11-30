-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.isPolyN_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:29.944796+00:00
-- url     : https://prove2.me/submissions/29810d2f-ea9e-42ff-b659-3cbcde178ecb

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
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {ι : Type*} [Fintype ι] {F : ℂ → ι → X} {N : ℕ}
    (h : ∀ i, IsPolyN (fun x => F x i) N) : IsPolyN F N := by
  choose c hc using h
  refine ⟨fun k i => c i k, fun x => ?_⟩
  beta_reduce
  funext i
  rw [Finset.sum_apply]
  exact hc i x
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
