-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.tf_inner_conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:29.443528+00:00
-- url     : https://prove2.me/submissions/76bf076c-cefc-4d57-a011-72f237984681

import Definitions.hex_53.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaB
import Definitions.hex_44.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaD
import Definitions.hex_d7.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaE
import Definitions.hex_ca.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaG
import Definitions.hex_5f.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G} [μ.IsInvInvariant]
theorem solution (a b : ℂ) :
    inner ℂ (starRingEnd ℂ a) (starRingEnd ℂ b) = starRingEnd ℂ (inner ℂ a b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
