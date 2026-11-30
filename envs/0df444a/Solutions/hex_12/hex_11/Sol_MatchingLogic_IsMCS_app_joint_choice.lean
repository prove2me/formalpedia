-- Prove2me | solution 1 for MatchingLogic.IsMCS.app_joint_choice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:32:33.02404+00:00
-- url     : https://prove2.me/submissions/93382702-08be-4ef4-abb5-adde09d92d84

module
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_f1.hex_53.Def_LeanPool_MatchingLogic_EntryIII_CanonicalChoice
public import Theorems.hex_cb.hex_3c.Thm_MatchingLogic_IsMCS_app_choice_at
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
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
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


section
@[expose] public section
namespace MatchingLogic
variable {S : Signature}
private theorem IsMCS.app_joint_choice_aux {Gamma : Set (Pattern S Nat)}
    (hM : IsMCS Gamma) {sigma : S.Sym}
    (Phi : Fin (S.arity sigma) -> Pattern S Nat)
    (psi : Pattern S Nat) (happ : Pattern.app sigma Phi ∈ Gamma)
    (selected : Finset (Fin (S.arity sigma))) :
    ∃ choose : Fin (S.arity sigma) -> Bool,
      Pattern.app sigma (Pattern.choiceArgs selected choose Phi psi) ∈ Gamma := by
  induction selected using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => false, ?_⟩
      have heq : Pattern.choiceArgs ∅ (fun _ => false) Phi psi = Phi := by
        funext i
        simp [Pattern.choiceArgs]
      simpa [heq] using happ
  | @insert i selected hi ih =>
      rcases ih with ⟨choose, hchosen⟩
      rcases hM.app_choice_at (Pattern.choiceArgs selected choose Phi psi) i psi
          hchosen with ⟨b, hb⟩
      let choose' := Function.update choose i b
      refine ⟨choose', ?_⟩
      have heq :
          Function.update (Pattern.choiceArgs selected choose Phi psi) i
              (Pattern.and (Pattern.choiceArgs selected choose Phi psi i)
                (if b then psi else Pattern.nt psi)) =
            Pattern.choiceArgs (insert i selected) choose' Phi psi := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [Pattern.choiceArgs, hi, choose']
        · simp [Pattern.choiceArgs, hji, choose']
      simpa only [heq] using hb
end MatchingLogic
end
end

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
namespace MatchingLogic
namespace IsMCS
theorem _root_.solution {Gamma : Set (Pattern S Nat)}
    (hM : IsMCS Gamma) {sigma : S.Sym}
    (Phi : Fin (S.arity sigma) -> Pattern S Nat)
    (psi : Pattern S Nat) (happ : Pattern.app sigma Phi ∈ Gamma) :
    ∃ choose : Fin (S.arity sigma) -> Bool,
      Pattern.app sigma (fun i =>
        Pattern.and (Phi i) (if choose i then psi else Pattern.nt psi)) ∈ Gamma := by
  rcases hM.app_joint_choice_aux Phi psi happ Finset.univ with ⟨choose, hchoose⟩
  refine ⟨choose, ?_⟩
  have heq : Pattern.choiceArgs Finset.univ choose Phi psi = fun i =>
      Pattern.and (Phi i) (if choose i then psi else Pattern.nt psi) := by
    funext i
    simp [Pattern.choiceArgs]
  simpa [heq] using hchoose
end IsMCS
end MatchingLogic
