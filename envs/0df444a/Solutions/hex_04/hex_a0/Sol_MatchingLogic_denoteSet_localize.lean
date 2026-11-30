-- Prove2me | solution 1 for MatchingLogic.denoteSet_localize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:25:48.069101+00:00
-- url     : https://prove2.me/submissions/fb1b7647-3d91-4546-ba3e-689269e28892

module
public import Definitions.hex_21.hex_55.Def_LeanPool_MatchingLogic_Boxes
public import Mathlib.Data.Set.Basic
public import Definitions.hex_e3.hex_b7.Def_LeanPool_MatchingLogic_Localization
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_c0.hex_fd.Thm_MatchingLogic_Model_reflTransGen_step_iff_exists_word
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_ac.hex_8f.Thm_MatchingLogic_denote_boxes
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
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
theorem _root_.solution (M : Model S) (ρ : Var → M.carrier)
    (Γ : Set (Pattern S Var)) :
    M.denoteSet ρ (localize Γ) =
      {u | ∀ v, Relation.ReflTransGen M.Step u v → v ∈ M.denoteSet ρ Γ} := by
  ext u
  simp only [Model.denoteSet, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hu v huv γ hγ
    obtain ⟨p, hp⟩ := (M.reflTransGen_step_iff_exists_word u v).mp huv
    have hbox : u ∈ M.denote ρ (boxes p γ) :=
      hu (boxes p γ) ⟨γ, hγ, p, rfl⟩
    rw [denote_boxes] at hbox
    exact hbox v hp
  · rintro hu ψ ⟨γ, hγ, p, rfl⟩
    rw [denote_boxes]
    intro v hp
    exact hu v ((M.reflTransGen_step_iff_exists_word u v).mpr ⟨p, hp⟩) γ hγ
end MatchingLogic
