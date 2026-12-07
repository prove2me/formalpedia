-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.adLW_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:47:48.891731+00:00
-- url     : https://prove2.me/submissions/1248e6ea-61d2-4a2e-8399-939a98ebcc68

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
variable (V : Submodule ℂ M)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)
theorem solution (a b : Fin n) (p : Fin n × Fin n) (w : List (Fin n × Fin n)) :
    adLW a b (p :: w) = Finsupp.mapDomain (· :: w) (adL a b p) + Finsupp.mapDomain (p :: ·) (adLW a b w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
