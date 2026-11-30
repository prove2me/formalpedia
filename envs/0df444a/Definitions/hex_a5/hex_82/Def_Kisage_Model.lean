-- Prove2me | Definitions.hex_a5.hex_82.Def_Kisage_Model
-- name    : Kisage_Model
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:45:29.434933+00:00
-- url     : https://prove2.me/theorems/a5822be6-0090-4682-955c-802e289b4059
-- title:
--   Model
-- statement:
--   Definitions and structural lemmas for Model, from Kaikei-e (Kaikei-e/kisage; see pinned Apache-2.0 LICENSE and README.md)'s pinned Kisage leaf-path reconciler safety and convergence theorems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Model.lean

set_option autoImplicit true
namespace Kisage
abbrev ActorID := Nat
abbrev PathID := Nat
abbrev Value := Nat
abbrev Token := Nat
abbrev Revision := Nat
inductive Observed where
  | absent
  | presentLeaf (val : Value)
  | presentRecord
  | presentOpaque
  | unknown
  deriving DecidableEq, Repr, Inhabited
inductive AncestorStatus where
  | clear
  | protectedAncestor
  | unknownAncestor
  deriving DecidableEq, Repr, Inhabited
inductive Origin where
  | created
  | modified
  deriving DecidableEq, Repr, Inhabited
inductive PendingOp where
  | set
  | delete
  deriving DecidableEq, Repr, Inhabited
structure PendingIntent where
  op : PendingOp
  expected : Option Value
  target : Option Value
  previousEntry : Option (Origin × Value)
  deriving DecidableEq, Repr, Inhabited
structure OwnerEntry where
  manager : ActorID
  origin : Origin
  lastApplied : Value
  pending : Option PendingIntent := none
  deriving DecidableEq, Repr, Inhabited
structure PermSet where
  set : Bool := false
  delete : Bool := false
  own : Bool := false
  resolve : Bool := false
  deriving DecidableEq, Repr, Inhabited
def permNone : PermSet := {}
def permOwn : PermSet := { own := true }
def permSetOwn : PermSet := { set := true, own := true }
def permDeleteOwn : PermSet := { delete := true, own := true }
def permOwnResolve : PermSet := { own := true, resolve := true }
def permRegular : PermSet := { set := true, delete := true, own := true }
def permAll : PermSet := { set := true, delete := true, own := true, resolve := true }
def PermSet.allows (granted req : PermSet) : Bool :=
  (!req.set || granted.set) &&
  (!req.delete || granted.delete) &&
  (!req.own || granted.own) &&
  (!req.resolve || granted.resolve)
inductive Mode where
  | apply
  | prune
  deriving DecidableEq, Repr, Inhabited
inductive OverlapKind where
  | none
  | foreignConflict
  | retiredCreatedOverlap
  | retiredModifiedPendingRelease
  deriving DecidableEq, Repr, Inhabited
def isObservationUnknown (obs : Observed) (anc : AncestorStatus) : Bool :=
  match obs, anc with
  | .unknown, _ => true
  | _, .unknownAncestor => true
  | _, _ => false
def isProtectedStructure (obs : Observed) (anc : AncestorStatus) : Bool :=
  match obs, anc with
  | _, .protectedAncestor => true
  | .presentRecord, _ => true
  | .presentOpaque, _ => true
  | _, _ => false
def inActiveDomain (actor : ActorID) (declared : Option Value) (owner : Option OwnerEntry) : Bool :=
  match declared, owner with
  | some _, _ => true
  | none, some e => e.manager == actor
  | none, none => false
end Kisage


