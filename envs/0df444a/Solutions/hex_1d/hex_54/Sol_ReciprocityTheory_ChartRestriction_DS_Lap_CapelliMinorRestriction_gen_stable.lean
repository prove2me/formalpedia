-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction.gen_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:34.409263+00:00
-- url     : https://prove2.me/submissions/8fbb12d7-ccff-40ba-8eb3-3d097390da2a

import Definitions.hex_33.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPA
import Definitions.hex_29.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ListProdMemOfForall
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) (a b : Fin n) {v : M}
    (hv : v ∈ genSub E V) : E a b v ∈ genSub E V :=
  Submodule.mem_sInf.mpr fun T hT => hT.2 a b v (Submodule.mem_sInf.mp hv T hT)
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorRestriction
