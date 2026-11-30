-- Prove2me | Definitions.hex_29.hex_06.Def_LeanPool_DeciSigma1_Semantics_Selector
-- name    : LeanPool_DeciSigma1_Semantics_Selector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T13:26:09.689523+00:00
-- url     : https://prove2.me/theorems/29065b89-13c7-4fb3-a9c0-4da94e295f17
-- title:
--   Selector
-- statement:
--   Definitions and structural lemmas for Selector, from Yaoyu Zhao; LeanPool contributors's pinned Decidability of the Sigma-one theory of non-structural subtyping development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Semantics/Selector.lean

module
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
public import Definitions.hex_18.hex_89.Def_LeanPool_DeciSigma1_Satisfiability_Shape
public import Theorems.hex_a8.hex_30.Thm_DeciSigma1_Constraints_base_signedVar
public import Theorems.hex_62.hex_19.Thm_DeciSigma1_Constraints_dual_eq_bot
public import Theorems.hex_45.hex_0f.Thm_DeciSigma1_Constraints_dual_eq_top
public import Theorems.hex_b8.hex_b7.Thm_DeciSigma1_Constraints_exists_eq_signedVar
public import Theorems.hex_ea.hex_55.Thm_DeciSigma1_Constraints_holdsT_map
public import Theorems.hex_64.hex_2b.Thm_DeciSigma1_Constraints_holds_false
public import Theorems.hex_95.hex_b1.Thm_DeciSigma1_Constraints_lowerAt_nil_iff
public import Theorems.hex_08.hex_50.Thm_DeciSigma1_Constraints_normalize_false_eq_bot
public import Theorems.hex_28.hex_c1.Thm_DeciSigma1_Constraints_normalize_false_eq_top
public import Theorems.hex_86.hex_c6.Thm_DeciSigma1_Constraints_normalize_not
public import Theorems.hex_a0.hex_d9.Thm_DeciSigma1_Constraints_normalized_signedVar
public import Theorems.hex_91.hex_54.Thm_DeciSigma1_Constraints_sat_false
public import Theorems.hex_e2.hex_09.Thm_DeciSigma1_Constraints_sat_signed_iff
public import Theorems.hex_5c.hex_63.Thm_DeciSigma1_Constraints_sign_signedVar
public import Theorems.hex_c0.hex_92.Thm_DeciSigma1_Constraints_signedDual_signedVar
public import Theorems.hex_c9.hex_ba.Thm_DeciSigma1_Constraints_signedVar_base_sign
public import Theorems.hex_48.hex_ce.Thm_DeciSigma1_Constraints_upperAt_nil_iff
public import Theorems.hex_c1.hex_16.Thm_DeciSigma1_Satisfiability_leastShape_fn_nil
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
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
public import Theorems.hex_18.hex_5f.Thm_DeciSigma1_Semantics_treeLe_top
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
attribute [local simp] DeciSigma1.Constraints.sat_false
attribute [local simp] DeciSigma1.Constraints.sat_signed_iff
attribute [local simp] DeciSigma1.Constraints.sign_signedVar
attribute [local simp] DeciSigma1.Constraints.signedDual_signedVar
attribute [local simp] DeciSigma1.Constraints.signedVar_base_sign
attribute [local simp] DeciSigma1.Constraints.upperAt_nil_iff
attribute [local simp] DeciSigma1.Satisfiability.leastShape_fn_nil
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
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


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace DeciSigma1.Semantics.SignSelection
open DeciSigma1.Constraints DeciSigma1.Constraints.Covariant DeciSigma1.Constraints.Signed
open DeciSigma1.Satisfiability
variable {n : ℕ} {V : Type*}
def flipV (z : (V × Bool)) : (V × Bool) := signedVar (base z) (!(sign z))
@[simp] theorem flipV_signedVar (u : V) (p : Bool) :
    flipV (signedVar u p) = signedVar u (!p) := by
  simp [flipV]
@[simp] theorem flipV_flipV (z : (V × Bool)) : flipV (flipV z) = z := by
  obtain ⟨u, p, rfl⟩ := exists_eq_signedVar z
  simp
def dualFlip : LitT n (V × Bool) → LitT n (V × Bool)
  | .le x y => .le (flipV y) (flipV x)
  | .leF x a => .fLe (flipV ∘ a) (flipV x)
  | .fLe a x => .leF (flipV x) (flipV ∘ a)
  | .eqBot x => .eqTop (flipV x)
  | .eqTop x => .eqBot (flipV x)
def FlipClosed (ψ : List (LitT n (V × Bool))) : Prop :=
  ∀ l ∈ ψ, dualFlip l ∈ ψ
section Exchange
variable {ψ : List (LitT n (V × Bool))}
end Exchange
def SameShape (a b : Tree n) : Prop := ∀ π, a.fn π = some .f ↔ b.fn π = some .f
theorem SameShape.domain {a b : Tree n} (h : SameShape a b) (π : List (Fin n)) :
    (a.fn π).isSome = (b.fn π).isSome := by
  apply Bool.eq_iff_iff.mpr
  induction π using List.reverseRecOn with
  | nil => simp [Tree.root_isSome]
  | append_singleton π i => simp only [Tree.child_isSome_iff, h π]
def mix (c : Fin n → Bool) (p : Bool) (a b : Tree n) (h : SameShape a b) : Tree n where
  fn π := if Bool.xor p (polarity c π) then b.fn π else a.fn π
  wf := by
    constructor
    · cases p
      · simpa using a.wf.1
      · simpa using b.wf.1
    · intro π i
      have hd := h.domain (π ++ [i])
      have hf := h π
      cases Bool.xor p (polarity c (π ++ [i])) <;>
        cases Bool.xor p (polarity c π) <;> simp_all [Tree.child_isSome_iff]
def SignCoherent (c : Fin n → Bool) (ψ : List (LitT n (V × Bool))) : Prop :=
  (∀ x y, LitT.le x y ∈ ψ → sign x = sign y) ∧
  (∀ u a, LitT.leF u a ∈ ψ → ∀ i, sign (a i) = Bool.xor (sign u) (c i)) ∧
    (∀ a u, LitT.fLe a u ∈ ψ → ∀ i, sign (a i) = Bool.xor (sign u) (c i))
def select (c : Fin n → Bool) (B : (V × Bool) → Tree n)
    (h : ∀ z, SameShape (B z) (dual B z)) (z : (V × Bool)) : Tree n :=
  mix c (sign z) (B z) (dual B z) (h z)
end DeciSigma1.Semantics.SignSelection


