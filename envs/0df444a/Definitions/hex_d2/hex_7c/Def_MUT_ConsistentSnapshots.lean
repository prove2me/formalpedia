-- Prove2me | Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots
-- name    : MUT_ConsistentSnapshots
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:52:30.436619+00:00
-- url     : https://prove2.me/theorems/d27caf0b-b1e2-5ca2-ba25-6ac5a0c39bdd
-- title:
--   Causal cuts, executable event swaps and captured local records
-- statement:
--   An executable trace carries explicit enabledness and deterministic transitions. The causal order permits an independent-exchange contract only for incomparable events. A recorded cut selects before/after subsequences and must be downward closed. Local records are process-filtered sequences. Unique message IDs are inserted on send and removed on receive. An external durable service atomically checks a request ID, performs its counted effect, and records that ID; this ledger is not part of the restored internal snapshot.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C17. Explicit finite-trace model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Basic
namespace MindUploadingTheory
def mutSnapshotRun {E S : Type} (step : E → S → S) (s : S) (events : List E) : S :=
  events.foldl (fun state event => step event state) s
def mutSnapshotExecutable {E S : Type} (enabled : S → E → Prop)
    (step : E → S → S) : S → List E → Prop
  | _, [] => True
  | s, e :: es => enabled s e ∧ mutSnapshotExecutable enabled step (step e s) es
def MUTIndependentExchange {E S : Type} [PartialOrder E]
    (enabled : S → E → Prop) (step : E → S → S) : Prop :=
  ∀ e f s, ¬ e ≤ f → ¬ f ≤ e →
    mutSnapshotExecutable enabled step s [e, f] →
      mutSnapshotExecutable enabled step s [f, e] ∧
        step f (step e s) = step e (step f s)
def mutCutBefore {E : Type} [DecidableEq E] (events : List E) (K : Finset E) : List E :=
  events.filter (fun e => decide (e ∈ K))
def mutCutAfter {E : Type} [DecidableEq E] (events : List E) (K : Finset E) : List E :=
  events.filter (fun e => decide (e ∉ K))
def MUTCutClosed {E : Type} [PartialOrder E] [DecidableEq E]
    (events : List E) (K : Finset E) : Prop :=
  ∀ e ∈ events, ∀ f ∈ events, f ≤ e → e ∈ K → f ∈ K
def mutProcessEvents {E P : Type} [DecidableEq P]
    (owner : E → P) (p : P) (events : List E) : List E :=
  events.filter (fun e => decide (owner e = p))
inductive MUTMessageAction (M : Type) where
  | internalEvent
  | send (message : M)
  | receive (message : M)
  deriving DecidableEq
def mutPendingStep {M : Type} [DecidableEq M]
    (pending : Finset M) (a : MUTMessageAction M) : Finset M :=
  match a with
  | .internalEvent => pending
  | .send m => insert m pending
  | .receive m => pending.erase m
def mutPendingMessages {E M : Type} [DecidableEq M]
    (action : E → MUTMessageAction M) (events : List E) : Finset M :=
  events.foldl (fun pending e => mutPendingStep pending (action e)) ∅
def mutMessageSends {E M : Type} [DecidableEq M]
    (action : E → MUTMessageAction M) (events : List E) : Finset M :=
  events.foldl (fun seen e => match action e with
    | .send m => insert m seen
    | _ => seen) ∅
def mutMessageReceives {E M : Type} [DecidableEq M]
    (action : E → MUTMessageAction M) (events : List E) : Finset M :=
  events.foldl (fun seen e => match action e with
    | .receive m => insert m seen
    | _ => seen) ∅
def mutExternalCommit {I : Type} [DecidableEq I]
    (state : Finset I × (I → ℕ)) (request : I) : Finset I × (I → ℕ) :=
  if request ∈ state.1 then state
  else (insert request state.1, fun i => state.2 i + if i = request then 1 else 0)
def mutExternalReplay {I : Type} [DecidableEq I]
    (state : Finset I × (I → ℕ)) (requests : List I) : Finset I × (I → ℕ) :=
  requests.foldl mutExternalCommit state
end MindUploadingTheory


