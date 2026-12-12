-- Prove2me | Definitions.hex_43.hex_a0.Def_MUT_MaximalFaithfulUpdates
-- name    : MUT_MaximalFaithfulUpdates
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:58:54.793243+00:00
-- url     : https://prove2.me/theorems/43a0ca24-58a6-53ee-b049-7b76ceccad4c
-- title:
--   Observable update permissions and the largest safe audit set
-- statement:
--   Beliefs and values are separate state components. The adopted response G updates both after an input or attempted write. A permission policy can depend only on the declared observable audit record. The maximal safe audit set consists of records for which every compatible update from every state with permitted value remains within the permitted value set K. Faithfulness requires accepting each declared legitimate experience and applying the original full G response. Rejected inputs stutter. The legitimate-history predicate follows G itself, not the guarded implementation.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C24. Explicit observation-class safety model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
noncomputable section
namespace MindUploadingTheory
def mutSafeAudit {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) : Set O :=
  {o | ∀ state action, state.2 ∈ K → observe state action = o →
      (G state action).2 ∈ K}
def MUTUpdateSafe {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (K : Set V) (permit : Set O) : Prop :=
  ∀ state action, state.2 ∈ K → observe state action ∈ permit →
    (G state action).2 ∈ K
def MUTUpdateFaithful {B V A O : Type}
    (observe : (B × V) → A → O) (K : Set V)
    (legitimate : (B × V) → A → Prop) (permit : Set O) : Prop :=
  ∀ state action, state.2 ∈ K → legitimate state action →
    observe state action ∈ permit
def mutGuardedValueUpdate {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (permit : Set O) (state : B × V) (action : A) : B × V := by
  classical
  exact if observe state action ∈ permit then G state action else state
def mutGuardedValueRun {B V A O : Type}
    (G : (B × V) → A → B × V) (observe : (B × V) → A → O)
    (permit : Set O) (state : B × V) (actions : List A) : B × V :=
  actions.foldl (mutGuardedValueUpdate G observe permit) state
def MUTLegitimateHistory {B V A : Type}
    (G : (B × V) → A → B × V) (legitimate : (B × V) → A → Prop) :
    B × V → List A → Prop
  | _, [] => True
  | state, action :: actions =>
    legitimate state action ∧ MUTLegitimateHistory G legitimate (G state action) actions
end MindUploadingTheory


