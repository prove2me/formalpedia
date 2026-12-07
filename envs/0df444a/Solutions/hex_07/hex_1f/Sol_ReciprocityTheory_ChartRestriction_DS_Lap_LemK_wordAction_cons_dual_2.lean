-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.wordAction_cons_dual
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:19:32.991962+00:00
-- url     : https://prove2.me/submissions/694e7803-b232-430e-9eda-60e248491a09

import Definitions.hex_f3.hex_0a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_MemEigenTensorSpaceIff
import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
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
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
theorem solution (E : Fin n → Fin n → Module.End ℂ MM) (p : Fin n × Fin n) (w : List (Fin n × Fin n))
    (x : MM) : wordE E (p :: w) x = E p.1 p.2 (wordE E w x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
