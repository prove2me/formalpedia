-- Prove2me | Definitions.hex_e8.hex_17.Def_LeanPool_DeciSigma1_Examples_Satisfiability
-- name    : LeanPool_DeciSigma1_Examples_Satisfiability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T14:32:01.751617+00:00
-- url     : https://prove2.me/theorems/e817ba4d-a3ab-4975-b34b-ae50c51f7298
-- title:
--   Satisfiability
-- statement:
--   Definitions and structural lemmas for Satisfiability, from Yaoyu Zhao; LeanPool contributors's pinned Decidability of the Sigma-one theory of non-structural subtyping development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Examples/Satisfiability.lean

module
public import Definitions.hex_78.hex_b3.Def_LeanPool_DeciSigma1_Full_Models_Signed_Transfer
public import Theorems.hex_f2.hex_88.Thm_DeciSigma1_Automata_lowerRun_nil
public import Theorems.hex_c4.hex_52.Thm_DeciSigma1_Automata_lowerRun_snoc
public import Theorems.hex_1d.hex_25.Thm_DeciSigma1_Automata_mem_down
public import Theorems.hex_4d.hex_02.Thm_DeciSigma1_Automata_mem_lowerStep
public import Theorems.hex_da.hex_48.Thm_DeciSigma1_Automata_mem_up
public import Theorems.hex_49.hex_62.Thm_DeciSigma1_Automata_mem_upperStep
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_c2.hex_24.Thm_DeciSigma1_Automata_upperRun_snoc
public import Theorems.hex_d8.hex_cf.Thm_DeciSigma1_Automata_upperStep_empty
public import Theorems.hex_f5.hex_5e.Thm_DeciSigma1_Constraints_GroundCompiler_extend_fresh
public import Theorems.hex_60.hex_ab.Thm_DeciSigma1_Constraints_GroundCompiler_extend_original
public import Theorems.hex_c3.hex_2e.Thm_DeciSigma1_Constraints_Ranked_Extension_satFin_iff
public import Theorems.hex_a8.hex_30.Thm_DeciSigma1_Constraints_base_signedVar
public import Theorems.hex_62.hex_19.Thm_DeciSigma1_Constraints_dual_eq_bot
public import Theorems.hex_45.hex_0f.Thm_DeciSigma1_Constraints_dual_eq_top
public import Theorems.hex_ea.hex_55.Thm_DeciSigma1_Constraints_holdsT_map
public import Theorems.hex_64.hex_2b.Thm_DeciSigma1_Constraints_holds_false
public import Theorems.hex_95.hex_b1.Thm_DeciSigma1_Constraints_lowerAt_nil_iff
public import Theorems.hex_08.hex_50.Thm_DeciSigma1_Constraints_normalize_false_eq_bot
public import Theorems.hex_28.hex_c1.Thm_DeciSigma1_Constraints_normalize_false_eq_top
public import Theorems.hex_86.hex_c6.Thm_DeciSigma1_Constraints_normalize_not
public import Theorems.hex_a0.hex_d9.Thm_DeciSigma1_Constraints_normalized_signedVar
public import Theorems.hex_98.hex_0e.Thm_DeciSigma1_Constraints_sat_append
public import Theorems.hex_a7.hex_06.Thm_DeciSigma1_Constraints_sat_cons
public import Theorems.hex_91.hex_54.Thm_DeciSigma1_Constraints_sat_false
public import Theorems.hex_5b.hex_16.Thm_DeciSigma1_Constraints_sat_lift
public import Theorems.hex_e2.hex_09.Thm_DeciSigma1_Constraints_sat_signed_iff
public import Theorems.hex_5c.hex_63.Thm_DeciSigma1_Constraints_sign_signedVar
public import Theorems.hex_c0.hex_92.Thm_DeciSigma1_Constraints_signedDual_signedVar
public import Theorems.hex_c9.hex_ba.Thm_DeciSigma1_Constraints_signedVar_base_sign
public import Theorems.hex_48.hex_ce.Thm_DeciSigma1_Constraints_upperAt_nil_iff
public import Theorems.hex_8a.hex_57.Thm_DeciSigma1_Full_Closure_configSet_assignmentOf
public import Theorems.hex_ca.hex_53.Thm_DeciSigma1_Full_Closure_flipEmb_apply
public import Theorems.hex_1a.hex_64.Thm_DeciSigma1_Full_Closure_mem_factList
public import Theorems.hex_0c.hex_36.Thm_DeciSigma1_Full_Closure_mem_negList
public import Theorems.hex_f1.hex_a0.Thm_DeciSigma1_Full_Models_GroundBound_holds_map
public import Theorems.hex_1a.hex_e7.Thm_DeciSigma1_Full_Models_PrefixPair_nonBottomPrefixes_realize
public import Theorems.hex_11.hex_9a.Thm_DeciSigma1_Full_Models_Signed_FinitePinning_symmetrize_toTree
public import Theorems.hex_bd.hex_55.Thm_DeciSigma1_Satisfiability_Covariant_satFinB_iff
public import Theorems.hex_b3.hex_1f.Thm_DeciSigma1_Satisfiability_SignSelection_selectedShape_domain
public import Theorems.hex_c1.hex_16.Thm_DeciSigma1_Satisfiability_leastShape_fn_nil
public import Theorems.hex_77.hex_47.Thm_DeciSigma1_Satisfiability_satFinB_iff
public import Theorems.hex_e5.hex_01.Thm_DeciSigma1_Satisfiability_satFin_iff
public import Theorems.hex_60.hex_c2.Thm_DeciSigma1_Satisfiability_satFinite_iff_signed
public import Theorems.hex_bb.hex_62.Thm_DeciSigma1_Semantics_FTree_height_bot
public import Theorems.hex_bd.hex_9b.Thm_DeciSigma1_Semantics_FTree_height_top
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_42.hex_11.Thm_DeciSigma1_Semantics_FiniteMedian_extendedLabel_toTree_nil
public import Theorems.hex_5a.hex_4f.Thm_DeciSigma1_Semantics_FiniteMedian_median_toTree
public import Theorems.hex_3a.hex_62.Thm_DeciSigma1_Semantics_SignSelection_mix_fn
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_8b.hex_0b.Thm_DeciSigma1_Semantics_Tree_descend_bot
public import Theorems.hex_5c.hex_fe.Thm_DeciSigma1_Semantics_Tree_descend_node
public import Theorems.hex_9d.hex_14.Thm_DeciSigma1_Semantics_Tree_descend_top
public import Theorems.hex_ad.hex_0b.Thm_DeciSigma1_Semantics_Tree_hasLabel_bot
public import Theorems.hex_21.hex_94.Thm_DeciSigma1_Semantics_Tree_hasLabel_nil
public import Theorems.hex_59.hex_19.Thm_DeciSigma1_Semantics_Tree_hasLabel_top
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
public import Theorems.hex_44.hex_53.Thm_DeciSigma1_Semantics_Tree_trace_bot
public import Theorems.hex_c4.hex_db.Thm_DeciSigma1_Semantics_Tree_trace_cons
public import Theorems.hex_76.hex_87.Thm_DeciSigma1_Semantics_Tree_trace_nil
public import Theorems.hex_ca.hex_16.Thm_DeciSigma1_Semantics_Tree_trace_top
public import Theorems.hex_29.hex_61.Thm_DeciSigma1_Semantics_bot_treeLe
public import Theorems.hex_b3.hex_b9.Thm_DeciSigma1_Semantics_dual_bot
public import Theorems.hex_10.hex_2a.Thm_DeciSigma1_Semantics_dual_fn
public import Theorems.hex_12.hex_b7.Thm_DeciSigma1_Semantics_dual_involutive
public import Theorems.hex_c1.hex_a6.Thm_DeciSigma1_Semantics_dual_le_iff
public import Theorems.hex_fb.hex_0d.Thm_DeciSigma1_Semantics_dual_node
public import Theorems.hex_58.hex_36.Thm_DeciSigma1_Semantics_dual_top
public import Theorems.hex_7c.hex_30.Thm_DeciSigma1_Semantics_fullTree_fn
public import Theorems.hex_74.hex_29.Thm_DeciSigma1_Semantics_node_treeLe_node_iff
public import Theorems.hex_94.hex_f8.Thm_DeciSigma1_Semantics_normalize_bot
public import Theorems.hex_51.hex_9a.Thm_DeciSigma1_Semantics_normalize_false_variance
public import Theorems.hex_17.hex_55.Thm_DeciSigma1_Semantics_normalize_fn
public import Theorems.hex_29.hex_b9.Thm_DeciSigma1_Semantics_normalize_involutive
public import Theorems.hex_f1.hex_b0.Thm_DeciSigma1_Semantics_normalize_node
public import Theorems.hex_f3.hex_57.Thm_DeciSigma1_Semantics_normalize_top
public import Theorems.hex_0b.hex_33.Thm_DeciSigma1_Semantics_normalize_true
public import Theorems.hex_5b.hex_00.Thm_DeciSigma1_Semantics_top_treeLe_iff
public import Theorems.hex_02.hex_73.Thm_DeciSigma1_Semantics_treeLe_bot_iff
public import Theorems.hex_c5.hex_02.Thm_DeciSigma1_Semantics_treeLe_false_iff_le
public import Theorems.hex_ee.hex_0f.Thm_DeciSigma1_Semantics_treeLe_refl
public import Theorems.hex_18.hex_5f.Thm_DeciSigma1_Semantics_treeLe_top
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.lowerRun_nil
attribute [local simp] DeciSigma1.Automata.lowerRun_snoc
attribute [local simp] DeciSigma1.Automata.mem_down
attribute [local simp] DeciSigma1.Automata.mem_lowerStep
attribute [local simp] DeciSigma1.Automata.mem_up
attribute [local simp] DeciSigma1.Automata.mem_upperStep
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Automata.upperRun_snoc
attribute [local simp] DeciSigma1.Automata.upperStep_empty
attribute [local simp] DeciSigma1.Constraints.GroundCompiler.extend_fresh
attribute [local simp] DeciSigma1.Constraints.GroundCompiler.extend_original
attribute [local simp] DeciSigma1.Constraints.base_signedVar
attribute [local simp] DeciSigma1.Constraints.dual_eq_bot
attribute [local simp] DeciSigma1.Constraints.dual_eq_top
attribute [local simp] DeciSigma1.Constraints.holdsT_map
attribute [local simp] DeciSigma1.Constraints.holds_false
attribute [local simp] DeciSigma1.Constraints.lowerAt_nil_iff
attribute [local simp] DeciSigma1.Constraints.normalize_false_eq_bot
attribute [local simp] DeciSigma1.Constraints.normalize_false_eq_top
attribute [local simp] DeciSigma1.Constraints.normalize_not
attribute [local simp] DeciSigma1.Constraints.normalized_signedVar
attribute [local simp] DeciSigma1.Constraints.sat_append
attribute [local simp] DeciSigma1.Constraints.sat_cons
attribute [local simp] DeciSigma1.Constraints.sat_false
attribute [local simp] DeciSigma1.Constraints.sat_lift
attribute [local simp] DeciSigma1.Constraints.sat_signed_iff
attribute [local simp] DeciSigma1.Constraints.sign_signedVar
attribute [local simp] DeciSigma1.Constraints.signedDual_signedVar
attribute [local simp] DeciSigma1.Constraints.signedVar_base_sign
attribute [local simp] DeciSigma1.Constraints.upperAt_nil_iff
attribute [local simp] DeciSigma1.Full.Closure.configSet_assignmentOf
attribute [local simp] DeciSigma1.Full.Closure.flipEmb_apply
attribute [local simp] DeciSigma1.Full.Closure.mem_factList
attribute [local simp] DeciSigma1.Full.Closure.mem_negList
attribute [local simp] DeciSigma1.Full.Models.GroundBound.holds_map
attribute [local simp] DeciSigma1.Full.Models.PrefixPair.nonBottomPrefixes_realize
attribute [local simp] DeciSigma1.Full.Models.Signed.FinitePinning.symmetrize_toTree
attribute [local simp] DeciSigma1.Satisfiability.SignSelection.selectedShape_domain
attribute [local simp] DeciSigma1.Satisfiability.leastShape_fn_nil
attribute [local simp] DeciSigma1.Semantics.FTree.height_bot
attribute [local simp] DeciSigma1.Semantics.FTree.height_top
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.FiniteMedian.extendedLabel_toTree_nil
attribute [local simp] DeciSigma1.Semantics.FiniteMedian.median_toTree
attribute [local simp] DeciSigma1.Semantics.SignSelection.mix_fn
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.descend_bot
attribute [local simp] DeciSigma1.Semantics.Tree.descend_node
attribute [local simp] DeciSigma1.Semantics.Tree.descend_top
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_bot
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_nil
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_top
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff
attribute [local simp] DeciSigma1.Semantics.Tree.trace_bot
attribute [local simp] DeciSigma1.Semantics.Tree.trace_cons
attribute [local simp] DeciSigma1.Semantics.Tree.trace_nil
attribute [local simp] DeciSigma1.Semantics.Tree.trace_top
attribute [local simp] DeciSigma1.Semantics.bot_treeLe
attribute [local simp] DeciSigma1.Semantics.dual_bot
attribute [local simp] DeciSigma1.Semantics.dual_fn
attribute [local simp] DeciSigma1.Semantics.dual_involutive
attribute [local simp] DeciSigma1.Semantics.dual_le_iff
attribute [local simp] DeciSigma1.Semantics.dual_node
attribute [local simp] DeciSigma1.Semantics.dual_top
attribute [local simp] DeciSigma1.Semantics.fullTree_fn
attribute [local simp] DeciSigma1.Semantics.node_treeLe_node_iff
attribute [local simp] DeciSigma1.Semantics.normalize_bot
attribute [local simp] DeciSigma1.Semantics.normalize_false_variance
attribute [local simp] DeciSigma1.Semantics.normalize_fn
attribute [local simp] DeciSigma1.Semantics.normalize_involutive
attribute [local simp] DeciSigma1.Semantics.normalize_node
attribute [local simp] DeciSigma1.Semantics.normalize_top
attribute [local simp] DeciSigma1.Semantics.normalize_true
attribute [local simp] DeciSigma1.Semantics.top_treeLe_iff
attribute [local simp] DeciSigma1.Semantics.treeLe_bot_iff
attribute [local simp] DeciSigma1.Semantics.treeLe_false_iff_le
attribute [local simp] DeciSigma1.Semantics.treeLe_top
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace DeciSigma1.Examples.Satisfiability
open DeciSigma1.Constraints DeciSigma1.Satisfiability DeciSigma1.Semantics
theorem inequality (n : ℕ) (c : Fin n → Bool) :
    satFinB c ([.le false true] : List (LitT n Bool)) = true := by
  apply (satFinB_iff _ _).mpr
  refine ⟨fun _ => .bot, ?_⟩
  simp [SatT, HoldsT, treeLe_refl]
example : satFinB (n := 0) (fun _ => false) ([.le false true] : List (LitT 0 Bool)) = true :=
  inequality 0 _
example : satFinB (n := 1) (fun _ => false) ([.le false true] : List (LitT 1 Bool)) = true :=
  inequality 1 _
theorem inconsistent (n : ℕ) : satFinB (fun _ => false)
    ([.eqTop false, .le false true, .eqBot true] : List (LitT n Bool)) = false := by
  simp only [Bool.eq_false_iff, ne_eq, satFinB_iff]
  rintro ⟨σ, hσ⟩
  have ht : (σ false).toTree = Tree.top := hσ (.eqTop false) (by simp)
  have hb : (σ true).toTree = Tree.bot := hσ (.eqBot true) (by simp)
  have hle : (σ false).toTree ≤ (σ true).toTree :=
    (treeLe_false_iff_le _ _).mp (hσ (.le false true) (by simp))
  rw [ht, hb] at hle
  exact Tree.top_ne_bot ((Tree.le_bot_iff _).mp hle)
example : satFinB (n := 0) (fun _ => false)
    ([.eqTop false, .le false true, .eqBot true] : List (LitT 0 Bool)) = false :=
  inconsistent 0
example : satFinB (n := 1) (fun _ => false)
    ([.eqTop false, .le false true, .eqBot true] : List (LitT 1 Bool)) = false :=
  inconsistent 1
example : satFinB (n := 0) (fun _ => false)
    ([.fLe (fun _ => ()) (), .leF () (fun _ => ())] : List (LitT 0 Unit)) = true := by
  apply (satFinB_iff _ _).mpr
  refine ⟨fun _ => .node (fun i => i.elim0), ?_⟩
  simp [SatT, HoldsT, treeLe_false_iff_le, FTree.toTree]
example : satFinB (n := 1) (fun _ => false)
    ([.fLe (fun _ => ()) (), .leF () (fun _ => ())] : List (LitT 1 Unit)) = false := by
  simp only [Bool.eq_false_iff, ne_eq, satFinB_iff, satFinite_iff_signed, satFin_iff]
  intro h
  apply h.2
  refine ⟨[0], ((), false), ((), false), by simp, ?_, .refl _, ?_⟩
  · exact LowerAt.cons (a := fun _ => ((), false)) (by simp [signed,
    signedLit]) (.refl _) (.nil (.refl _))
  · exact UpperAt.cons (b := fun _ => ((), false)) (.refl _) (by simp [signed,
    signedLit]) (.nil (.refl _))
end DeciSigma1.Examples.Satisfiability


