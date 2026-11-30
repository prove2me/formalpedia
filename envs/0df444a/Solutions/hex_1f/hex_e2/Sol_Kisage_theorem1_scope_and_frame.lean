-- Prove2me | solution 1 for Kisage.theorem1_scope_and_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:32:48.683393+00:00
-- url     : https://prove2.me/submissions/e72f1fd3-9ab3-4ec8-932c-e6584e26443a

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_e8.hex_48.Thm_Kisage_buildOps_some_implies_authorized
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode)
    (hWork : (planPath inp mode).envOp.isSome = true ∨
             (planPath inp mode).metadataCandidate.isSome = true ∨
             (planPath inp mode).ownershipUpdate.isSome = true) :
    (planPath inp mode).decision = .authorized ∧
    PermSet.allows inp.granted (planPath inp mode).requiredPerms = true ∧
    (planPath inp mode).inMA = true := by
  have hDec : (planPath inp mode).decision = .authorized :=
    buildOps_some_implies_authorized inp.path inp.actor (planPath inp mode).decision
      (planPath inp mode).action inp.declared (planPath inp mode).recovery.virtualOwner inp.obs hWork
  have hUnres : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = false := by
    by_cases hU : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = true
    · unfold planPath at hDec
      simp [hU] at hDec
    · exact Bool.eq_false_iff.mpr hU
  have hAuthSel : authorizeSelection (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted = .authorized := by
    unfold planPath at hDec ⊢
    simpa [hUnres] using hDec
  have ⟨hSelCand, hPerm⟩ := authorizeSelection_eq_authorized (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted hAuthSel
  have hInMA : (planPath inp mode).inMA = true := by
    have hNotOutside : (planPath inp mode).stateClass ≠ .outsideDomain := by
      intro hOut
      unfold planPath at hSelCand hOut
      dsimp only at hSelCand hOut
      rw [hOut] at hSelCand
      cases mode <;> contradiction
    unfold planPath at hNotOutside ⊢
    dsimp only at hNotOutside ⊢
    unfold classifyPath at hNotOutside
    cases hDecl : inp.declared with
    | some _ =>
      unfold inActiveDomain
      simp
    | none =>
      rw [hDecl] at hNotOutside
      cases hVirt : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner with
      | none =>
        rw [hVirt] at hNotOutside
        exact False.elim (hNotOutside rfl)
      | some ve =>
        rw [hVirt] at hNotOutside
        by_cases hMgr : (ve.manager != inp.actor) = true
        · simp [hMgr] at hNotOutside
        · simp only [Bool.not_eq_true, bne_eq_false_iff_eq] at hMgr
          unfold inActiveDomain
          simp [hMgr]
  exact ⟨hDec, hPerm, hInMA⟩
end Kisage
