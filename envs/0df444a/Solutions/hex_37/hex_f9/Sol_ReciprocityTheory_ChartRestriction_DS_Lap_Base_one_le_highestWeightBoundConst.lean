-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.one_le_highestWeightBoundConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:15.261583+00:00
-- url     : https://prove2.me/submissions/dca7556e-64d2-468c-b80c-17accc711cce

import Definitions.hex_5e.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_DoubleSumDiagSplit
import Definitions.hex_65.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (d Λ₀ : Fin n → ℝ) : 1 ≤ highestWeightBoundConst ε d Λ₀ := by
  unfold highestWeightBoundConst
  have h1 : 0 ≤ ∑ a, |d a| := sum_nonneg fun a _ => abs_nonneg _
  have h2 : 0 ≤ ∑ a, |Λ₀ a| := sum_nonneg fun a _ => abs_nonneg _
  have h3 := abs_nonneg (nsq (rho n) - nsq (rhoN ε - rhoC ε))
  linarith
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
