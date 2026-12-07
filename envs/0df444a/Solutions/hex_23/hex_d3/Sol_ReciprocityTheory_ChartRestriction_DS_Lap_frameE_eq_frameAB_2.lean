-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.frameE_eq_frameAB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:09.601479+00:00
-- url     : https://prove2.me/submissions/54856bea-d288-4427-9c87-5a93f1477b12

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Matrix ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
universe u
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
theorem solution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (E : Fin n → Fin n → Module.End ℂ M) :
    frameE Q E = EvalC.frameAB (Q⁻¹)ᵀ Qᵀ E := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
