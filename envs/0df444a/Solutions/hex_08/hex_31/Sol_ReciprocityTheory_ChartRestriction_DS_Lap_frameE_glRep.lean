-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.frameE_glRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:47:48.679601+00:00
-- url     : https://prove2.me/submissions/42615fdb-f818-4db5-87aa-62f019ecfe07

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Theorems.hex_23.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_frameE_eq_frameAB
import Theorems.hex_f8.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_frameAB_glRel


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
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q * Q⁻¹ = 1)
    (E : Fin n → Fin n → Module.End ℂ M) (hE : IsGlRep E) : IsGlRep (frameE Q E) := by
  rw [frameE_eq_frameAB]
  exact EvalC.frameAB_glRel _ _ (by rw [← Matrix.transpose_mul, hQ, Matrix.transpose_one]) E hE
end ReciprocityTheory.ChartRestriction.DS.Lap
