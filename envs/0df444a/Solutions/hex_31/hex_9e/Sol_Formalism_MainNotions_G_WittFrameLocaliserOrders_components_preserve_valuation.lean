-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.components_preserve_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:56.558922+00:00
-- url     : https://prove2.me/submissions/b1215425-14b4-4388-b3ce-b1135196ba90

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_63.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_multidegree_fun
import Theorems.hex_c4.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_substitution_weighted_homog
import Theorems.hex_27.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mem_multidegree_filter
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution : ComponentsPreserveValuation := by
  intro R _ ι _ LL n _ S G d
  unfold valS
  apply Finset.inf_mono
  intro z hz
  unfold sDegs at hz ⊢
  rw [Finset.mem_biUnion] at hz ⊢
  obtain ⟨m', hm', hz'⟩ := hz
  have hWH : IsWeightedHomogeneous letterWeight (twistSub LL S (lastIdx n) (multidegreeComponent d G)) d := by
    unfold multidegreeComponent
    rw [map_sum]
    apply IsWeightedHomogeneous.sum
    intro m hm
    have h := twist_substitution_weighted_homog LL S (lastIdx n) m (G.coeff m)
    rwa [weight_eq_multidegree_fun, mem_multidegree_filter G d m hm] at h
  have hwt : Finsupp.weight letterWeight m' = d := hWH (mem_support_iff.1 hm')
  have hsplit : G = multidegreeComponent d G +
      ∑ m ∈ G.support.filter (fun m => ¬ (fun i => multideg m i) = d), monomial m (G.coeff m) := by
    unfold multidegreeComponent
    rw [Finset.sum_filter_add_sum_filter_not]
    exact G.support_sum_monomial_coeff.symm
  have key : (twistSub LL S (lastIdx n) (multidegreeComponent d G)).coeff m' = (twistSub LL S (lastIdx n) G).coeff m' := by
    conv_rhs => rw [hsplit]
    rw [map_add, coeff_add, map_sum, coeff_sum, Finset.sum_eq_zero, add_zero]
    intro m hm
    apply (twist_substitution_weighted_homog LL S (lastIdx n) m (G.coeff m)).coeff_eq_zero
    intro h
    apply (Finset.mem_filter.1 hm).2
    rw [← weight_eq_multidegree_fun, ← h, hwt]
  refine ⟨m', ?_, key ▸ hz'⟩
  rw [mem_support_iff] at hm' ⊢
  rwa [← key]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
