-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_trace_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:57:31.858812+00:00
-- url     : https://prove2.me/submissions/b97ae3fd-0af7-4358-8698-070efcea0d8b

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA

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
theorem _root_.solution (T : S7.KType ε Λ) (k : S7.KG ε) :
    star (LinearMap.trace ℂ T.V (T.op k).toLinearMap) =
      ∑ a, ⟪T.op k (stdOrthonormalBasis ℂ T.V a), stdOrthonormalBasis ℂ T.V a⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ T.V), star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact inner_conj_symm _ _
end ReciprocityTheory.ChartRestriction.DS
