-- Prove2me | solution 1 for Kisage.classifyPath_protected_not_env_action
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:08:00.360426+00:00
-- url     : https://prove2.me/submissions/97e1094f-a844-470d-9811-4c1ceee6def7

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (declared : Option Value) (obs : Observed) (anc : AncestorStatus)
    (virtualOwner : Option OwnerEntry) (overlap : OverlapKind) (hasUnres : Bool)
    (hProt : isProtectedStructure obs anc = true) :
    let act := selectModeAction (classifyPath actor declared obs anc virtualOwner overlap hasUnres)
    act ≠ .setLeaf ∧ act ≠ .deleteLeaf := by
  unfold classifyPath
  cases declared with
  | some _ =>
    cases overlap with
    | retiredCreatedOverlap | foreignConflict => simp [selectModeAction]
    | retiredModifiedPendingRelease =>
      cases virtualOwner with
      | none =>
        by_cases hU : hasUnres = true <;> simp [hU, selectModeAction]
      | some e =>
        by_cases hM : (e.manager != actor) = true
        · simp [hM, selectModeAction]
        · by_cases hP : (e.pending.isSome || hasUnres) = true <;> simp [hM, hP, selectModeAction]
    | none =>
      cases virtualOwner with
      | none => simp [hProt, selectModeAction]
      | some e =>
        by_cases hM : (e.manager != actor) = true
        · simp [hM, selectModeAction]
        · by_cases hP : e.pending.isSome = true <;> simp [hM, hP, hProt, selectModeAction]
  | none =>
    cases virtualOwner with
    | none => simp [selectModeAction]
    | some e =>
      by_cases hM : (e.manager != actor) = true
      · simp [hM, selectModeAction]
      · by_cases hP : e.pending.isSome = true
        · simp [hM, hP, selectModeAction]
        · cases hO : e.origin with
          | modified =>
            by_cases hU : isObservationUnknown obs anc = true <;> simp [hM, hP, hO, hU, selectModeAction]
          | created =>
            by_cases hOv : (overlap == .retiredCreatedOverlap) = true <;> simp [hM, hP, hO, hOv, hProt, selectModeAction]
end Kisage
