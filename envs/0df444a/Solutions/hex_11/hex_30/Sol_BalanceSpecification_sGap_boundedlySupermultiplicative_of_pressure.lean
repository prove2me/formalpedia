-- Prove2me | solution 1 for BalanceSpecification.sGap_boundedlySupermultiplicative_of_pressure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:55:43.542702+00:00
-- url     : https://prove2.me/submissions/e7c2148b-b912-4fab-988a-955d8dcb6ea3

module
public import Definitions.hex_99.hex_ea.Def_BalanceSpecificaton_SGapEntropy
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic
public import Definitions.hex_bc.hex_ae.Def_BalanceSpecificaton_SGapBSM
public import Theorems.hex_a9.hex_0a.Thm_BalanceSpecification_sGap_wordCount_le_uniform_pressure_bound
public import Theorems.hex_1b.hex_3c.Thm_BalanceSpecification_bsm_iff_wordCount_exp_bound
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_cf.hex_12.Thm_BalanceSpecification_mem_renewalFinset
public import Theorems.hex_6d.hex_00.Thm_BalanceSpecification_mem_renewalGaps
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_6e.hex_a6.Thm_BalanceSpecification_nil_mem_generatedWords
public import Theorems.hex_cd.hex_e3.Thm_BalanceSpecification_periodicConfiguration_shift
public import Theorems.hex_d2.hex_4a.Thm_BalanceSpecification_renewalCount_zero
public import Theorems.hex_6c.hex_98.Thm_BalanceSpecification_sGapListConcat_cons
public import Theorems.hex_c8.hex_c8.Thm_BalanceSpecification_sGapListConcat_nil
public import Theorems.hex_fd.hex_6f.Thm_BalanceSpecification_sGapShift_nonempty
public import Theorems.hex_26.hex_98.Thm_BalanceSpecification_sGap_entropy_eq_log_of_pressure
public import Theorems.hex_6f.hex_c4.Thm_BalanceSpecification_sGap_partial_pressure_le_one
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_renewalFinset
attribute [local simp] BalanceSpecification.mem_renewalGaps
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.nil_mem_generatedWords
attribute [local simp] BalanceSpecification.periodicConfiguration_shift
attribute [local simp] BalanceSpecification.renewalCount_zero
attribute [local simp] BalanceSpecification.sGapListConcat_cons
attribute [local simp] BalanceSpecification.sGapListConcat_nil
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification
open Filter Set
open scoped Topology
namespace BalanceSpecification
theorem _root_.solution
    [TopologicalSpace Bool] [DiscreteTopology Bool] {S : Set ℕ} (hS : S.Nonempty)
    {β : ℝ} (hβ : 1 < β)
    (hroot : HasSum (fun s : S => (β⁻¹)^(s.val + 1)) 1) :
    BoundedlySupermultiplicative (language (sGapShift S)) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hupper := sGap_wordCount_le_uniform_pressure_bound hS hβ
    (sGap_partial_pressure_le_one hβpos hroot)
  have hent := sGap_entropy_eq_log_of_pressure hS hβ hroot
  apply (bsm_iff_wordCount_exp_bound (sGapShift_nonempty hS)).mpr
  refine ⟨1 + β⁻¹ * ((1 - β⁻¹)⁻¹)^2, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hβpos.le) (sq_nonneg _))
  · intro n
    simpa only [hent, Real.exp_nat_mul, Real.exp_log hβpos] using hupper n
end BalanceSpecification
