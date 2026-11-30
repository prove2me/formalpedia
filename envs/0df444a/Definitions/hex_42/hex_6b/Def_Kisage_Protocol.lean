-- Prove2me | Definitions.hex_42.hex_6b.Def_Kisage_Protocol
-- name    : Kisage_Protocol
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:00:55.782527+00:00
-- url     : https://prove2.me/theorems/426b1693-e4be-4a44-b213-b1cedb7753c8
-- title:
--   Protocol
-- statement:
--   Definitions and structural lemmas for Protocol, from Kaikei-e (Kaikei-e/kisage; see pinned Apache-2.0 LICENSE and README.md)'s pinned Kisage leaf-path reconciler safety and convergence theorems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Protocol.lean

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
namespace Kisage
inductive EnvExecution where
  | create (path : PathID) (actor : ActorID) (target : Value)
  | update (path : PathID) (actor : ActorID) (origin : Origin) (previous target : Value)
  | delete (path : PathID) (actor : ActorID) (previous : Value)
  deriving DecidableEq, Repr
def EnvExecution.actor : EnvExecution → ActorID
  | .create _ a _ | .update _ a _ _ _ | .delete _ a _ => a
def EnvExecution.beforeOwner : EnvExecution → Option OwnerEntry
  | .create .. => none
  | .update _ a o v _ => some { manager := a, origin := o, lastApplied := v }
  | .delete _ a v => some { manager := a, origin := .created, lastApplied := v }
def EnvExecution.intentEntry : EnvExecution → OwnerEntry
  | .create _ a t => {
      manager := a
      origin := .modified
      lastApplied := t
      pending := some { op := .set, expected := none, target := some t, previousEntry := none }
    }
  | .update _ a o v t => {
      manager := a
      origin := o
      lastApplied := v
      pending := some { op := .set, expected := some v, target := some t, previousEntry := some (o, v) }
    }
  | .delete _ a v => {
      manager := a
      origin := .created
      lastApplied := v
      pending := some { op := .delete, expected := some v, target := none, previousEntry := some (.created, v) }
    }
def EnvExecution.afterOwner : EnvExecution → Option OwnerEntry
  | .create _ a t => some { manager := a, origin := .created, lastApplied := t }
  | .update _ a o _ t => some { manager := a, origin := o, lastApplied := t }
  | .delete .. => none
def EnvExecution.expected : EnvExecution → Observed
  | .create .. => .absent
  | .update _ _ _ v _ | .delete _ _ v => .presentLeaf v
def EnvExecution.result : EnvExecution → Observed
  | .create _ _ t | .update _ _ _ _ t => .presentLeaf t
  | .delete .. => .absent
def EnvExecution.op : EnvExecution → EnvOp
  | .create p _ t => .set p none t
  | .update p _ _ v t => .set p (some v) t
  | .delete p _ v => .delete p v
def EnvExecution.isCreate : EnvExecution → Bool
  | .create .. => true
  | _ => false
def EntryProvenance (witness : Option ActorID) (owner : Option OwnerEntry) : Prop :=
  ∀ e, owner = some e →
    (e.origin = .created → witness = some e.manager) ∧
    (∀ p v, e.pending = some p → p.previousEntry = some (.created, v) → witness = some e.manager)
structure ProtocolState where
  durableEnv : Observed
  visibleEnv : Observed
  targetStabilized : Bool
  ancestor : AncestorStatus := .clear
  storeEntry : Option OwnerEntry
  foreignReservation : Option ActorID
  unrelatedForeignPending : Option OwnerEntry
  initialForeignPending : Option OwnerEntry
  createdSessionWitness : Option ActorID
  active : Option EnvExecution := none
  applied : Bool := false
  validated : Bool := false
  plannedInput : Option PathInput := none
  plannedMode : Mode := .apply
  gate : BatchGateResult := { blocked := true, envChanges := [], metadataCandidates := [], ownershipUpdates := [] }
  deriving DecidableEq, Repr
def initialProtocolState (obs : Observed) (owner : Option OwnerEntry)
    (reservation : Option ActorID) (foreignPending : Option OwnerEntry)
    (history : Option ActorID) : ProtocolState :=
  {
      durableEnv := obs
      visibleEnv := obs
      targetStabilized := true
      storeEntry := owner
      foreignReservation := reservation
      unrelatedForeignPending := foreignPending
      initialForeignPending := foreignPending
      createdSessionWitness := history
    }
def initProtocolState : ProtocolState := initialProtocolState .absent none none none none
inductive StepLabel where
  | observe
  | plan (mode : Mode)
  | intent (execution : EnvExecution)
  | providerApply (execution : EnvExecution)
  | validate
  | stabilize
  | commit (indeterminate : Bool)
  | crash (powerLoss : Bool)
  | recover (actor : ActorID) (granted : PermSet)
  | adopt (actor : ActorID) (val : Value) (granted : PermSet)
  | release (actor : ActorID) (granted : PermSet)
  | externalWrite (obs : Observed)
  deriving DecidableEq, Repr
structure ProtocolInvariant (s : ProtocolState) : Prop where
  createdProvenance : EntryProvenance s.createdSessionWitness s.storeEntry
  actorExclusivity : s.foreignReservation ≠ none → s.storeEntry = none
  activeIntent : ∀ ex, s.active = some ex → s.storeEntry = some ex.intentEntry
  appliedIntent : s.applied = true → s.active.isSome = true
  creationAuthenticity : ∀ ex, s.active = some ex → s.applied = true →
    ex.isCreate = true → s.createdSessionWitness = some ex.actor
  validatedApplication : s.validated = true → s.applied = true ∧
    ∃ ex, s.active = some ex ∧ s.visibleEnv = ex.result
  stabilizedEnvironment : s.targetStabilized = true → s.durableEnv = s.visibleEnv
  normalBatchAllOrNothing : s.active.isSome = true → s.gate.blocked = false
  foreignNonOverlappingPendingPreserved : s.unrelatedForeignPending = s.initialForeignPending
inductive Step : ProtocolState → StepLabel → ProtocolState → Prop where
  | observe (s) : Step s .observe s
  | plan (s : ProtocolState) (inp : PathInput) (others : List PathInput) (mode : Mode)
      (unresolved quarantined : Bool)
      (hIdle : s.active = none)
      (hOwner : inp.owner = s.storeEntry) (hObs : inp.obs = s.visibleEnv)
      (hAnc : inp.anc = s.ancestor)
      (hForeign : s.foreignReservation ≠ none → inp.overlap = .foreignConflict) :
      Step s (.plan mode) { s with
          plannedInput := some inp
          plannedMode := mode
          gate := gateBatch (planPath inp mode :: others.map (fun i => planPath i mode)) unresolved quarantined
        }
  | intent (s : ProtocolState) (ex : EnvExecution) (inp : PathInput)
      (hIdle : s.active = none) (hPlanned : s.plannedInput = some inp)
      (hGate : s.gate.blocked = false) (hMember : ex.op ∈ s.gate.envChanges)
      (hActor : inp.actor = ex.actor)
      (hPlan : (planPath inp s.plannedMode).envOp = some ex.op)
      (hOwner : s.storeEntry = ex.beforeOwner) (hInputOwner : inp.owner = ex.beforeOwner)
      (hObs : s.visibleEnv = ex.expected) (hInputObs : inp.obs = ex.expected)
      (hForeign : s.foreignReservation = none) :
      Step s (.intent ex) { s with
          storeEntry := some ex.intentEntry
          active := some ex
          applied := false
          validated := false
        }
  | providerApply (s : ProtocolState) (ex : EnvExecution)
      (hActive : s.active = some ex) (hNotApplied : s.applied = false)
      (hIntent : s.storeEntry = some ex.intentEntry) (hExpected : s.visibleEnv = ex.expected)
      (hGate : s.gate.blocked = false) :
      Step s (.providerApply ex) { s with
          visibleEnv := ex.result
          targetStabilized := false
          applied := true
          validated := false
          createdSessionWitness := if ex.isCreate then some ex.actor else s.createdSessionWitness
        }
  | validate (s : ProtocolState) (ex : EnvExecution)
      (hActive : s.active = some ex) (hApplied : s.applied = true)
      (hResult : s.visibleEnv = ex.result) :
      Step s .validate { s with validated := true }
  | stabilize (s : ProtocolState) :
      Step s .stabilize { s with durableEnv := s.visibleEnv, targetStabilized := true }
  | commit (s : ProtocolState) (ex : EnvExecution)
      (hActive : s.active = some ex) (hValidated : s.validated = true)
      (hApplied : s.applied = true) (hResult : s.visibleEnv = ex.result)
      (hStab : s.targetStabilized = true) (hGate : s.gate.blocked = false) :
      Step s (.commit false) { s with
          storeEntry := ex.afterOwner
          active := none
          applied := false
          validated := false
          plannedInput := none
        }
  | commitIndeterminate (s : ProtocolState) : Step s (.commit true) s
  | crash (s : ProtocolState) (powerLoss : Bool) :
      Step s (.crash powerLoss) { s with
        visibleEnv := if powerLoss then s.durableEnv else s.visibleEnv
        targetStabilized := if powerLoss then true else s.targetStabilized
        active := none
        applied := false
        validated := false
        plannedInput := none }
  | recover (s : ProtocolState) (actor : ActorID) (anc : AncestorStatus) (granted : PermSet)
      (hIdle : s.active = none) (hAnc : anc = s.ancestor)
      (hAuth : (pureRecoverPath actor s.storeEntry s.visibleEnv anc granted).authorized = true)
      (hStab : s.targetStabilized = true) :
      Step s (.recover actor granted) { s with
        storeEntry := (pureRecoverPath actor s.storeEntry s.visibleEnv anc granted).virtualOwner
        applied := false
        validated := false
        plannedInput := none }
  | metadataAdopt (s : ProtocolState) (path : PathID) (actor : ActorID) (val : Value) (inp : PathInput)
      (hPlanned : s.plannedInput = some inp) (hInputOwner : inp.owner = s.storeEntry)
      (hInputObs : inp.obs = s.visibleEnv) (hActor : inp.actor = actor)
      (hPlan : (planPath inp s.plannedMode).metadataCandidate = some (.adoptModified path val))
      (hIdle : s.active = none) (hOwner : s.storeEntry = none)
      (hObs : s.visibleEnv = .presentLeaf val) (hStab : s.targetStabilized = true)
      (hForeign : s.foreignReservation = none) (hGate : s.gate.blocked = false)
      (hUpdate : OwnershipUpdate.upsert path {
          manager := actor
          origin := .modified
          lastApplied := val
        } false ∈ s.gate.ownershipUpdates) :
      Step s (.commit false) { s with
          storeEntry := some { manager := actor, origin := .modified, lastApplied := val }
          applied := false
          validated := false
          plannedInput := none
          createdSessionWitness := none
        }
  | metadataRemove (s : ProtocolState) (path : PathID) (inp : PathInput)
      (hPlanned : s.plannedInput = some inp) (hInputOwner : inp.owner = s.storeEntry)
      (hInputObs : inp.obs = s.visibleEnv)
      (hPlan : (planPath inp s.plannedMode).ownershipUpdate = some (.remove path false))
      (hIdle : s.active = none) (hStab : s.targetStabilized = true)
      (hSettled : ∀ e, s.storeEntry = some e → e.pending = none)
      (hGate : s.gate.blocked = false)
      (hUpdate : OwnershipUpdate.remove path false ∈ s.gate.ownershipUpdates) :
      Step s (.commit false) { s with
          storeEntry := none
          applied := false
          validated := false
          plannedInput := none
          createdSessionWitness := none
        }
  | adopt (s : ProtocolState) (actor : ActorID) (val : Value) (granted : PermSet)
      (hIdle : s.active = none) (hObs : s.visibleEnv = .presentLeaf val)
      (hAnc : s.ancestor = .clear)
      (hPerm : PermSet.allows granted permOwnResolve = true)
      (hStab : s.targetStabilized = true) (hForeign : s.foreignReservation = none)
      (hOwner : ∀ e, s.storeEntry = some e → e.manager = actor ∧ e.pending = none) :
      Step s (.adopt actor val granted) { s with
        storeEntry := some { manager := actor, origin := .modified, lastApplied := val }
        applied := false
        validated := false
        plannedInput := none
        createdSessionWitness := none }
  | release (s : ProtocolState) (actor : ActorID) (granted : PermSet) (e : OwnerEntry)
      (hIdle : s.active = none) (hOwner : s.storeEntry = some e) (hMgr : e.manager = actor)
      (hNoPend : e.pending = none) (hKnown : isObservationUnknown s.visibleEnv s.ancestor = false)
      (hPerm : PermSet.allows granted permOwnResolve = true)
      (hStab : s.targetStabilized = true) :
      Step s (.release actor granted) { s with
          storeEntry := none
          applied := false
          validated := false
          plannedInput := none
          createdSessionWitness := none
        }
  | externalWrite (s : ProtocolState) (obs : Observed) (anc : AncestorStatus) :
      Step s (.externalWrite obs) { s with
          visibleEnv := obs
          ancestor := anc
          targetStabilized := false
          active := none
          applied := false
          validated := false
          plannedInput := none
        }
inductive Reachable : ProtocolState → Prop where
  | initial (obs : Observed) (owner : Option OwnerEntry) (reservation : Option ActorID)
      (foreignPending : Option OwnerEntry) (history : Option ActorID)
      (hHistory : EntryProvenance history owner)
      (hExclusive : reservation ≠ none → owner = none) :
      Reachable (initialProtocolState obs owner reservation foreignPending history)
  | step {s s' : ProtocolState} {lbl : StepLabel} : Reachable s → Step s lbl s' → Reachable s'
def StepLabel.isNormalExecution : StepLabel → Bool
  | .intent _ | .providerApply _ | .commit false => true
  | _ => false
end Kisage


