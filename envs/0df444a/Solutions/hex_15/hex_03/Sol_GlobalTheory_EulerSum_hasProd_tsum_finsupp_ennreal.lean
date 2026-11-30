-- Prove2me | solution 1 for GlobalTheory.EulerSum.hasProd_tsum_finsupp_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:59:44.22443+00:00
-- url     : https://prove2.me/submissions/dc6cbc6c-8736-47cb-9b2b-3cee5bdef417

import Mathlib
import Definitions.hex_66.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumTupleProdOfSummableNormComplex
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumExpNegAbsIntLtTop
import Definitions.hex_35.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdTsumEqTsumIndicatorEnnreal
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_EulerSum_prod_tsum_eq_tsum_indicator_ennreal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerSum
variable {I X : Type} [Zero X]
namespace GlobalTheory.EulerSum
theorem _root_.solution (f : I → X → ℝ≥0∞) (hf0 : ∀ v, f v 0 = 1) :
    HasProd (fun v => ∑' x, f v x) (∑' l : I →₀ X, l.prod f) := by
  classical
  have hmono : Monotone (fun S : Finset I => ∏ v ∈ S, ∑' x, f v x) := by
    intro S T hST
    exact Finset.prod_le_prod_of_subset_of_one_le' hST
      (fun v _ _ => (hf0 v).symm.le.trans (ENNReal.le_tsum 0))
  have hsup : ⨆ S : Finset I, ∏ v ∈ S, ∑' x, f v x = ∑' l : I →₀ X, l.prod f := by
    simp_rw [prod_tsum_eq_tsum_indicator_ennreal f hf0]
    refine le_antisymm (iSup_le fun S => ENNReal.tsum_le_tsum fun l => ?_) ?_
    · exact Set.indicator_le_self _ _ l
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun T => le_iSup_of_le (T.biUnion Finsupp.support) ?_
      calc ∑ l ∈ T, l.prod f
          = ∑ l ∈ T, ({l : I →₀ X | l.support ⊆ T.biUnion Finsupp.support}.indicator
              (fun l => l.prod f) l) :=
            Finset.sum_congr rfl fun l hl =>
              (Set.indicator_of_mem (show l ∈ {l : I →₀ X | l.support ⊆ T.biUnion Finsupp.support}
                from Finset.subset_biUnion_of_mem Finsupp.support hl) (fun l : I →₀ X => l.prod f)).symm
        _ ≤ _ := ENNReal.sum_le_tsum T
  have := tendsto_atTop_iSup hmono
  rw [hsup] at this
  exact this
end GlobalTheory.EulerSum
