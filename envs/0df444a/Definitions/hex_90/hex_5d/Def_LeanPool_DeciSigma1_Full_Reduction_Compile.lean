-- Prove2me | Definitions.hex_90.hex_5d.Def_LeanPool_DeciSigma1_Full_Reduction_Compile
-- name    : LeanPool_DeciSigma1_Full_Reduction_Compile
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-22T14:15:19.348803+00:00
-- url     : https://prove2.me/theorems/905d6217-4697-4084-b96c-684a1764a386
-- title:
--   Compile
-- statement:
--   Definitions and structural lemmas for Compile, from Yaoyu Zhao; LeanPool contributors's pinned Decidability of the Sigma-one theory of non-structural subtyping development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Full/Reduction/Compile.lean

module
public import Definitions.hex_25.hex_0d.Def_LeanPool_DeciSigma1_Full_Reduction_Realization
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Theorems.hex_f2.hex_88.Thm_DeciSigma1_Automata_lowerRun_nil
public import Theorems.hex_c4.hex_52.Thm_DeciSigma1_Automata_lowerRun_snoc
public import Theorems.hex_1d.hex_25.Thm_DeciSigma1_Automata_mem_down
public import Theorems.hex_4d.hex_02.Thm_DeciSigma1_Automata_mem_lowerStep
public import Theorems.hex_da.hex_48.Thm_DeciSigma1_Automata_mem_up
public import Theorems.hex_49.hex_62.Thm_DeciSigma1_Automata_mem_upperStep
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_c2.hex_24.Thm_DeciSigma1_Automata_upperRun_snoc
public import Theorems.hex_d8.hex_cf.Thm_DeciSigma1_Automata_upperStep_empty
public import Theorems.hex_d0.hex_50.Thm_DeciSigma1_Constraints_UpperAt_map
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
public import Theorems.hex_91.hex_54.Thm_DeciSigma1_Constraints_sat_false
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
public import Theorems.hex_21.hex_86.Thm_DeciSigma1_Full_Reduction_upperStep_eq_empty_of_disjoint
public import Theorems.hex_b3.hex_1f.Thm_DeciSigma1_Satisfiability_SignSelection_selectedShape_domain
public import Theorems.hex_c1.hex_16.Thm_DeciSigma1_Satisfiability_leastShape_fn_nil
public import Theorems.hex_bb.hex_62.Thm_DeciSigma1_Semantics_FTree_height_bot
public import Theorems.hex_bd.hex_9b.Thm_DeciSigma1_Semantics_FTree_height_top
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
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
attribute [local simp] DeciSigma1.Full.Closure.configSet_assignmentOf
attribute [local simp] DeciSigma1.Full.Closure.flipEmb_apply
attribute [local simp] DeciSigma1.Full.Closure.mem_factList
attribute [local simp] DeciSigma1.Full.Closure.mem_negList
attribute [local simp] DeciSigma1.Full.Models.GroundBound.holds_map
attribute [local simp] DeciSigma1.Full.Models.PrefixPair.nonBottomPrefixes_realize
attribute [local simp] DeciSigma1.Satisfiability.SignSelection.selectedShape_domain
attribute [local simp] DeciSigma1.Satisfiability.leastShape_fn_nil
attribute [local simp] DeciSigma1.Semantics.FTree.height_bot
attribute [local simp] DeciSigma1.Semantics.FTree.height_top
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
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
namespace DeciSigma1.Full.Reduction
open DeciSigma1.Constraints DeciSigma1.Full.Closure
variable {n k : Nat} {V : Type} [Fintype V] [DecidableEq V]
abbrev State (V : Type) := Option (Finset (V × Bool) × Finset (V × Bool))
abbrev Good (c : Fin n → Bool) (Γ : List (LitT n V)) (P Q : Finset (V × Bool)) : Prop :=
  Disjoint (Q ∪ P.map flipEmb) (factReachableVariables c Γ)
def mkState (c : Fin n → Bool) (Γ : List (LitT n V))
    (P Q : Finset (V × Bool)) : State V :=
  Automata.guardedPair (Good c Γ) P Q
namespace Compile
def step (c : Fin n → Bool) (Γ : List (LitT n V)) : State V → Fin n → State V :=
  Automata.guardedStep (Automata.upperStep (signed c Γ))
      (Automata.lowerStep (signed c Γ))
    (Good c Γ)
def rejected (c : Fin n → Bool) (Γ : List (LitT n V)) : State V → Bool
  | none => false
  | some (P, _) => decide (Disjoint P (forbiddenPredecessors c Γ))
def admitted : State V → State V → Bool
  | some (Ph, Qh), some (Pt, _) => decide ((Pt ∩ (Qh ∪ Ph.map flipEmb)).Nonempty)
  | _, _ => false
theorem step_of_rejected {c : Fin n → Bool} {Γ : List (LitT n V)} {s : State V}
    (hr : rejected c Γ s = true) (l : Fin n) (hne : step c Γ s l ≠ none) :
    ∃ Q', step c Γ s l = some (∅, Q') := by
  match s with
  | none => simp [rejected] at hr
  | some (P, Q) =>
    simp only [rejected, decide_eq_true_eq] at hr
    simp only [step, Automata.guardedStep, Automata.guardedPair,
      upperStep_eq_empty_of_disjoint P l hr] at hne ⊢
    split_ifs at hne ⊢
    · exact ⟨_, rfl⟩
    · exact absurd rfl hne
end Compile
def seedName (q : V × V) (m : Bool) : V × Bool :=
  (if m then q.2 else q.1, m)
def exclusionName (q : V × V) (m : Bool) : V × Bool :=
  (if m then q.1 else q.2, m)
def compile (c : Fin n → Bool) (Γ : List (LitT n V))
    (q : Fin k → V × V) (m : Fin k → Bool) : Readers.StructuralReader (Fin n) (State V) k where
  step := Compile.step c Γ
  start := fun i => mkState c Γ
    (Automata.up (signed c Γ) (seedName (q i) (m i)))
    (Automata.down (signed c Γ) (exclusionName (q i) (m i)))
  dead := none
  rejected := Compile.rejected c Γ
  admitted := Compile.admitted
  step_dead := fun _ => rfl
  rejected_dead := rfl
  rejected_step := by
    intro s l hr hne
    obtain ⟨Q', he⟩ := Compile.step_of_rejected hr l hne
    rw [he]; simp [Compile.rejected]
  not_admitted_step_of_rejected := by
    intro p s l hr hne
    obtain ⟨Q', he⟩ := Compile.step_of_rejected hr l hne
    rw [he]
    cases p with
    | none => rfl
    | some p => simp [Compile.admitted]
end DeciSigma1.Full.Reduction
namespace DeciSigma1.Full.Reduction
open DeciSigma1.Readers
open DeciSigma1.Constraints DeciSigma1.Full.Closure
variable {n k : Nat} {V : Type} [Fintype V] [DecidableEq V]
def EligibleWord (c : Fin n → Bool) (Γ : List (LitT n V)) (x y : V × Bool) (w : List (Fin n)) :
    Prop :=
  Disjoint (Automata.lowerRun (signed c Γ) y w ∪
    (Automata.upperRun (signed c Γ) x w).map flipEmb) (factReachableVariables c Γ)
variable {c : Fin n → Bool} {Γ : List (LitT n V)}
  {q : Fin k → V × V} {m : Fin k → Bool}
end DeciSigma1.Full.Reduction
namespace DeciSigma1.Full.Reduction
open DeciSigma1.Constraints DeciSigma1.Full.Closure DeciSigma1.Readers.Table
variable {n k : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {c : Fin n → Bool} {Γ : List (LitT n V)}
  {q : Fin k → V × V} {m : Fin k → Bool}
end DeciSigma1.Full.Reduction
namespace DeciSigma1.Full.Reduction
open DeciSigma1.Constraints
variable {n k : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {c : Fin n → Bool} {Γ : List (LitT n V)} {q : Fin k → V × V}
end DeciSigma1.Full.Reduction


