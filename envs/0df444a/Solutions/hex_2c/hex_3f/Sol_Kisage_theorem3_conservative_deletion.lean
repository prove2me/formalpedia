-- Prove2me | solution 1 for Kisage.theorem3_conservative_deletion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:34:13.84415+00:00
-- url     : https://prove2.me/submissions/e13db88b-f2a0-473a-853d-6468e7323b70

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
import Theorems.hex_74.hex_37.Thm_Kisage_buildEnvOp_eq_delete_implies
import Theorems.hex_4e.hex_48.Thm_Kisage_authorizeSelection_eq_authorized

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (inp : PathInput) (mode : Mode) (p : PathID) (v : Value)
    (hDel : (planPath inp mode).envOp = some (.delete p v)) :
    mode = .prune ∧
    inp.declared = none ∧
    PermSet.allows inp.granted permDeleteOwn = true ∧
    ∃ e actual,
      (planPath inp mode).recovery.virtualOwner = some e ∧
      (e.manager != inp.actor) = false ∧
      e.origin = .created ∧
      e.pending = none ∧
      inp.obs = .presentLeaf actual ∧
      (actual == e.lastApplied) = true ∧
      v = e.lastApplied := by
  have ⟨hDec, hActDel, hDecl⟩ := buildEnvOp_eq_delete_implies
    inp.path (planPath inp mode).decision (planPath inp mode).action
    inp.declared (planPath inp mode).recovery.virtualOwner inp.obs p v hDel
  have hUnres : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = false := by
    by_cases hU : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved = true
    · unfold planPath at hDec
      simp [hU] at hDec
    · exact Bool.eq_false_iff.mpr hU
  have hAuthSel : authorizeSelection (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted = .authorized := by
    unfold planPath at hDec ⊢
    simpa [hUnres] using hDec
  have ⟨hSelCand, hPermAllow⟩ := authorizeSelection_eq_authorized (planPath inp mode).selection (planPath inp mode).requiredPerms inp.granted hAuthSel
  have hScEq : (planPath inp mode).stateClass = .retiredCreatedPrunable := by
    unfold planPath at hActDel ⊢
    dsimp only at hActDel ⊢
    cases hSc : classifyPath inp.actor inp.declared inp.obs inp.anc (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner inp.overlap (inp.hasUnresolvedSelfPending || (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).unresolved) <;>
      simp_all [selectModeAction]
  have hModePrune : mode = .prune := by
    unfold planPath at hSelCand hScEq
    dsimp only at hSelCand hScEq
    rw [hScEq] at hSelCand
    cases mode <;> simp_all [selectModeKind]
  subst hModePrune
  have hReqPermEq : (planPath inp .prune).requiredPerms = permDeleteOwn := by
    unfold planPath at hScEq ⊢
    dsimp only at hScEq ⊢
    rw [hScEq]
    rfl
  rw [hReqPermEq] at hPermAllow
  change buildEnvOp inp.path (planPath inp .prune).decision (planPath inp .prune).action inp.declared (planPath inp .prune).recovery.virtualOwner inp.obs = some (.delete p v) at hDel
  rw [hDec, hActDel, hDecl] at hDel
  unfold planPath at hScEq
  dsimp only at hScEq
  unfold classifyPath at hScEq
  rw [hDecl] at hScEq
  cases hVirt : (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner with
  | none =>
    rw [hVirt] at hScEq
    contradiction
  | some e =>
    change (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner = some e at hVirt
    rw [hVirt] at hScEq
    by_cases hMgr : (e.manager != inp.actor) = true
    · simp [hMgr] at hScEq
    · simp only [Bool.not_eq_true] at hMgr
      simp only [hMgr, Bool.false_eq_true, ↓reduceIte] at hScEq
      cases hPend : e.pending with
      | some _ => simp [hPend] at hScEq
      | none =>
        simp only [hPend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hScEq
        cases hOrig : e.origin with
        | modified =>
          rw [hOrig] at hScEq
          by_cases hU : isObservationUnknown inp.obs inp.anc = true <;> simp [hU] at hScEq
        | created =>
          rw [hOrig] at hScEq
          by_cases hOv : (inp.overlap == .retiredCreatedOverlap) = true
          · simp [hOv] at hScEq
          · simp only [Bool.not_eq_true] at hOv
            simp only [hOv, Bool.false_eq_true, ↓reduceIte] at hScEq
            by_cases hAnom : (isObservationUnknown inp.obs inp.anc || isProtectedStructure inp.obs inp.anc || (inp.overlap == .foreignConflict)) = true
            · simp [hAnom] at hScEq
            · simp only [Bool.not_eq_true] at hAnom
              simp only [hAnom, Bool.false_eq_true, ↓reduceIte] at hScEq
              cases hObs : inp.obs with
              | absent | presentRecord | presentOpaque | unknown =>
                rw [hObs] at hScEq
                contradiction
              | presentLeaf actual =>
                rw [hObs] at hScEq hDel
                by_cases hMatch : (actual == e.lastApplied) = true
                · change buildEnvOp inp.path .authorized .deleteLeaf none (pureRecoverPath inp.actor inp.owner inp.obs inp.anc inp.granted).virtualOwner (.presentLeaf actual) = some (.delete p v) at hDel
                  rw [hVirt] at hDel
                  unfold buildEnvOp at hDel
                  injection hDel with hDelEq
                  injection hDelEq with _ hValEq
                  exact ⟨rfl, hDecl, hPermAllow, e, actual, hVirt, hMgr, hOrig, hPend, rfl, hMatch, hValEq.symm⟩
                · simp [hMatch] at hScEq
end Kisage
