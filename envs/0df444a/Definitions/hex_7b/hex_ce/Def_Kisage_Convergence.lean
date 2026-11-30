-- Prove2me | Definitions.hex_7b.hex_ce.Def_Kisage_Convergence
-- name    : Kisage_Convergence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:00:45.849246+00:00
-- url     : https://prove2.me/theorems/7bceb3f1-eeea-5cee-8d75-bd5754b43dfd
-- title:
--   Convergence
-- statement:
--   Definitions and structural lemmas for Convergence, from Kaikei-e (Kaikei-e/kisage; see pinned Apache-2.0 LICENSE and README.md)'s pinned Kisage leaf-path reconciler safety and convergence theorems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Convergence.lean

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
namespace Kisage
def isMatchA (actor : ActorID) (declared : Option Value) (obs : Observed) (owner : Option OwnerEntry) : Bool :=
  match declared with
  | some desired =>
    match obs, owner with
    | .presentLeaf actual, some e =>
      (e.manager == actor) && e.pending.isNone && (actual == desired) && (e.lastApplied == desired)
    | _, _ => false
  | none =>
    match owner with
    | none => true
    | some e => e.manager != actor
def pathRank (actor : ActorID) (declared : Option Value) (obs : Observed) (owner : Option OwnerEntry) : Nat :=
  if isMatchA actor declared obs owner then
    0
  else
    match declared with
    | some desired =>
      match obs with
      | .presentLeaf actual =>
        if actual == desired then 1 else 2
      | _ => 2
    | none =>
      match owner with
      | none => 0
      | some e =>
        if e.manager != actor then 0
        else
          match e.origin with
          | .modified => 1
          | .created =>
            match obs with
            | .absent => 1
            | _ => 2
def totalRank (inputs : List PathInput) : Nat :=
  inputs.foldl (fun acc inp => acc + pathRank inp.actor inp.declared inp.obs inp.owner) 0
def executeStableStep (inp : PathInput) (mode : Mode) : PathInput :=
  let p := planPath inp mode
  let nextObs : Observed :=
    match p.envOp with
    | some (.set _ _ target) => .presentLeaf target
    | some (.delete _ _) => .absent
    | none => inp.obs
  let nextOwner : Option OwnerEntry :=
    match p.ownershipUpdate with
    | some (.upsert _ entry _) => some entry
    | some (.remove _ _) => none
    | none => p.recovery.virtualOwner
  { inp with obs := nextObs, owner := nextOwner }
inductive ApplyReadyLeaf (path : PathID) (actor : ActorID) : PathInput → Prop where
  | unownedAbsent (desired : Value) :
      ApplyReadyLeaf path actor {
        path := path, actor := actor, declared := some desired,
        obs := .absent, anc := .clear, owner := none,
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
  | unownedMatching (desired : Value) :
      ApplyReadyLeaf path actor {
        path := path, actor := actor, declared := some desired,
        obs := .presentLeaf desired, anc := .clear, owner := none,
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
  | selfOwnedDeclared (desired actual : Value) (orig : Origin) :
      ApplyReadyLeaf path actor {
        path := path, actor := actor, declared := some desired,
        obs := .presentLeaf actual, anc := .clear,
        owner := some { manager := actor, origin := orig, lastApplied := actual, pending := none },
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
  | retiredModified (val : Value) (obs : Observed) (hKnown : isObservationUnknown obs .clear = false) :
      ApplyReadyLeaf path actor {
        path := path, actor := actor, declared := none,
        obs := obs, anc := .clear,
        owner := some { manager := actor, origin := .modified, lastApplied := val, pending := none },
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
  | retiredCreatedAbsent (val : Value) :
      ApplyReadyLeaf path actor {
        path := path, actor := actor, declared := none,
        obs := .absent, anc := .clear,
        owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
inductive ReconcilableLeaf (path : PathID) (actor : ActorID) : PathInput → Prop where
  | applyReady {inp : PathInput} (h : ApplyReadyLeaf path actor inp) :
      ReconcilableLeaf path actor inp
  | retiredCreatedPresent (val : Value) :
      ReconcilableLeaf path actor {
        path := path, actor := actor, declared := none,
        obs := .presentLeaf val, anc := .clear,
        owner := some { manager := actor, origin := .created, lastApplied := val, pending := none },
        granted := permRegular, overlap := .none, hasUnresolvedSelfPending := false
      }
end Kisage


