-- Prove2me | solution 1 for MatchingLogic.finiteLocalCompleteness_of_finiteLocalModelExistence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:29:48.928668+00:00
-- url     : https://prove2.me/submissions/9d559ced-c4f6-4887-88b8-40f877c26b4b

module
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_b4.hex_40.Def_LeanPool_MatchingLogic_EntryIII_FiniteReduction
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.NeZero
public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.SetLike
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Theorems.hex_4f.hex_9c.Thm_MatchingLogic_countertheory_locConsistent_of_not_provable
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_cb.hex_3f.Thm_MatchingLogic_Model_denote_conj_eq_denoteSet_list
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
public import Theorems.hex_67.hex_f8.Thm_MatchingLogic_denote_nt
public import Theorems.hex_f9.hex_9f.Thm_MatchingLogic_denote_var
attribute [local simp] MatchingLogic.FV_app
attribute [local simp] MatchingLogic.FV_bot
attribute [local simp] MatchingLogic.FV_box
attribute [local simp] MatchingLogic.FV_boxes
attribute [local simp] MatchingLogic.FV_dia
attribute [local simp] MatchingLogic.FV_ex
attribute [local simp] MatchingLogic.FV_imp
attribute [local simp] MatchingLogic.FV_var
attribute [local simp] MatchingLogic.Model.reachWord_cons
attribute [local simp] MatchingLogic.Model.reachWord_nil
attribute [local simp] MatchingLogic.boxes_cons
attribute [local simp] MatchingLogic.boxes_nil
attribute [local simp] MatchingLogic.denote_app
attribute [local simp] MatchingLogic.denote_bot
attribute [local simp] MatchingLogic.denote_ex
attribute [local simp] MatchingLogic.denote_imp
attribute [local simp] MatchingLogic.denote_var



set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature} {Var : Type} [DecidableEq Var]
namespace MatchingLogic
theorem _root_.solution
    (hmodel : FiniteLocalModelExistence S Var) :
    FiniteLocalCompleteness S Var := by
  intro l phi hlocal
  by_contra hnot
  have hconsistent :
      LocConsistent {delta | delta ∈ [conj l, Pattern.nt phi]} :=
    countertheory_locConsistent_of_not_provable hnot
  obtain ⟨M, rho, u, hu⟩ := hmodel [conj l, Pattern.nt phi] hconsistent
  have hu' : ∀ delta ∈ [conj l, Pattern.nt phi], u ∈ M.denote rho delta := by
    simpa only [Model.denoteSet, Set.mem_iInter, Set.mem_ofPred_eq] using hu
  have huConj : u ∈ M.denote rho (conj l) := by
    exact hu' (conj l) (by simp)
  have huPremises : u ∈ M.denoteSet rho {delta | delta ∈ l} := by
    rwa [← M.denote_conj_eq_denoteSet_list]
  have huPhi : u ∈ M.denote rho phi := hlocal M rho huPremises
  have huNotPhi : u ∈ M.denote rho (Pattern.nt phi) := by
    exact hu' (Pattern.nt phi) (by simp)
  have hnotPhi : u ∉ M.denote rho phi := by
    simpa only [denote_nt, Set.mem_compl_iff] using huNotPhi
  exact hnotPhi huPhi
end MatchingLogic
