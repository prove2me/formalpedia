-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_cont_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:57:18.271536+00:00
-- url     : https://prove2.me/submissions/7e747d5f-50db-4f24-a1d2-9b7c62b719e4

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
import Theorems.hex_28.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_op


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (T : S7.KType ε Λ) :
    Continuous fun k : S7.KG ε => star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) := by
  let tr : (T.V →L[ℂ] T.V) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (LinearMap.trace ℂ T.V ∘ₗ ContinuousLinearMap.coeLM ℂ)
  exact (tr.continuous.comp (cont_op T)).star
end ReciprocityTheory.ChartRestriction.DS
