-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gb_rhoC_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:43:22.853434+00:00
-- url     : https://prove2.me/submissions/fc80c2af-e33e-4cfc-b079-6166351c4a7c

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
import Theorems.hex_43.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_cnt
import Theorems.hex_f5.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_lfD_single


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (ε : Fin n → Bool) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    1 ≤ rhoC ε a - rhoC ε b := by
  have h := lfD_cnt (fun c => ε c = ε a) hab
  have h1 : (univ.filter fun c => c = a ∧ ε c = ε a).card = 1 := by
    rw [lfD_single]; simp
  have h2 : (univ.filter fun c => c = b ∧ ε c = ε a).card = 1 := by
    rw [lfD_single]; simp [he]
  simp only [rhoC, ← he]
  rw [h1, h2] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  have : (0 : ℝ) ≤ ((univ.filter fun c => a < c ∧ c < b ∧ ε c = ε a).card : ℝ) := Nat.cast_nonneg _
  linarith
end ReciprocityTheory.ChartRestriction.DS.TRGap
