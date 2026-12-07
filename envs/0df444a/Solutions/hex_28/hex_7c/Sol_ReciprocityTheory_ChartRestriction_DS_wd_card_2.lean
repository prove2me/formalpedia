-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.wd_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:56.212928+00:00
-- url     : https://prove2.me/submissions/23eb3bba-4c5a-4820-b4c6-151598e92e25

import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ b, if p b then (1:ℝ) else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
