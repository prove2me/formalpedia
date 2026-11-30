-- Prove2me | Definitions.hex_8d.hex_b9.Def_Kisage_Recover
-- name    : Kisage_Recover
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T20:02:07.102502+00:00
-- url     : https://prove2.me/theorems/8db91302-dcb4-40db-93de-bcc5034ed174
-- title:
--   Recover
-- statement:
--   Definitions and structural lemmas for Recover, from Kaikei-e (Kaikei-e/kisage; see pinned Apache-2.0 LICENSE and README.md)'s pinned Kisage leaf-path reconciler safety and convergence theorems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Recover.lean

import Definitions.hex_a5.hex_82.Def_Kisage_Model
set_option autoImplicit true
namespace Kisage
inductive RecoveryKind where
  | none
  | createDemotedModified
  | createCanceled
  | updateConfirmed
  | updateCanceled
  | deleteConfirmed
  | deleteCanceled
  | pendingUnknown
  | pendingConflict
  deriving DecidableEq, Repr, Inhabited
structure RecoveryResult where
  kind : RecoveryKind
  isCandidate : Bool
  authorized : Bool
  unresolved : Bool
  virtualOwner : Option OwnerEntry
  deriving DecidableEq, Repr, Inhabited
def classifyPendingIntent
    (actor : ActorID)
    (pend : PendingIntent)
    (obs : Observed)
    (anc : AncestorStatus) : RecoveryKind × Option (Option OwnerEntry) :=
  if isObservationUnknown obs anc then
    (.pendingUnknown, none)
  else if anc != .clear then
    (.pendingConflict, none)
  else
    match pend.op, pend.previousEntry, pend.target with
    | .set, none, some t =>
      match obs with
      | .presentLeaf v =>
        if v == t then
          (.createDemotedModified, some (some { manager := actor, origin := .modified, lastApplied := t, pending := none }))
        else
          (.pendingConflict, none)
      | .absent =>
        (.createCanceled, some none)
      | _ =>
        (.pendingConflict, none)
    | .set, some (prevOrigin, prevVal), some t =>
      match obs with
      | .presentLeaf v =>
        if v == t then
          (.updateConfirmed, some (some { manager := actor, origin := prevOrigin, lastApplied := t, pending := none }))
        else if v == prevVal then
          (.updateCanceled, some (some { manager := actor, origin := prevOrigin, lastApplied := prevVal, pending := none }))
        else
          (.pendingConflict, none)
      | _ =>
        (.pendingConflict, none)
    | .delete, some (prevOrigin, prevVal), none =>
      match obs with
      | .absent =>
        (.deleteConfirmed, some none)
      | .presentLeaf v =>
        if v == prevVal then
          (.deleteCanceled, some (some { manager := actor, origin := prevOrigin, lastApplied := prevVal, pending := none }))
        else
          (.pendingConflict, none)
      | _ =>
        (.pendingConflict, none)
    | _, _, _ =>
      (.pendingConflict, none)
def pureRecoverPath
    (actor : ActorID)
    (owner : Option OwnerEntry)
    (obs : Observed)
    (anc : AncestorStatus)
    (granted : PermSet) : RecoveryResult :=
  match owner with
  | none =>
    { kind := .none, isCandidate := false, authorized := false, unresolved := false, virtualOwner := none }
  | some e =>
    if e.manager != actor then
      { kind := .none, isCandidate := false, authorized := false, unresolved := false, virtualOwner := some e }
    else
      match e.pending with
      | none =>
        { kind := .none, isCandidate := false, authorized := false, unresolved := false, virtualOwner := some e }
      | some pend =>
        let (kind, candidateAfter) := classifyPendingIntent actor pend obs anc
        match candidateAfter with
        | none =>
          { kind := kind, isCandidate := false, authorized := false, unresolved := true, virtualOwner := some e }
        | some nextOwner =>
          if PermSet.allows granted permOwn then
            { kind := kind, isCandidate := true, authorized := true, unresolved := false, virtualOwner := nextOwner }
          else
            { kind := kind, isCandidate := true, authorized := false, unresolved := true, virtualOwner := some e }
end Kisage


