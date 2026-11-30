-- Prove2me | solution 1 for DeciSigma1.Semantics.normalize_true
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:41:02.591281+00:00
-- url     : https://prove2.me/submissions/82f95e78-acd7-40c6-8825-cbb5d7c166ff

module
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_d5.hex_16.Def_LeanPool_DeciSigma1_Semantics_Order
public import Theorems.hex_17.hex_55.Thm_DeciSigma1_Semantics_normalize_fn
public import Theorems.hex_29.hex_b9.Thm_DeciSigma1_Semantics_normalize_involutive
public import Theorems.hex_94.hex_f8.Thm_DeciSigma1_Semantics_normalize_bot
public import Theorems.hex_f3.hex_57.Thm_DeciSigma1_Semantics_normalize_top
public import Theorems.hex_f1.hex_b0.Thm_DeciSigma1_Semantics_normalize_node
public import Theorems.hex_51.hex_9a.Thm_DeciSigma1_Semantics_normalize_false_variance
public import Theorems.hex_10.hex_2a.Thm_DeciSigma1_Semantics_dual_fn
public import Theorems.hex_12.hex_b7.Thm_DeciSigma1_Semantics_dual_involutive
public import Theorems.hex_b3.hex_b9.Thm_DeciSigma1_Semantics_dual_bot
public import Theorems.hex_58.hex_36.Thm_DeciSigma1_Semantics_dual_top
public import Theorems.hex_fb.hex_0d.Thm_DeciSigma1_Semantics_dual_node
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff


attribute [local simp] DeciSigma1.Semantics.normalize_fn
attribute [local simp] DeciSigma1.Semantics.normalize_involutive
attribute [local simp] DeciSigma1.Semantics.normalize_bot
attribute [local simp] DeciSigma1.Semantics.normalize_top
attribute [local simp] DeciSigma1.Semantics.normalize_node
attribute [local simp] DeciSigma1.Semantics.normalize_false_variance
attribute [local simp] DeciSigma1.Semantics.dual_fn
attribute [local simp] DeciSigma1.Semantics.dual_involutive
attribute [local simp] DeciSigma1.Semantics.dual_bot
attribute [local simp] DeciSigma1.Semantics.dual_top
attribute [local simp] DeciSigma1.Semantics.dual_node

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
variable {n : ℕ}
namespace DeciSigma1.Semantics
theorem _root_.solution (c : Fin n → Bool) (t : Tree n) :
    Tree.normalize c true t = Tree.dual (Tree.normalize c false t) := by
  apply Tree.ext; funext π
  cases h : t.fn π with
  | none => simp [h]
  | some a => cases hp : polarity c π <;> simp [h, hp]
end DeciSigma1.Semantics
