-- Prove2me | Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
-- name    : MUT_FreshExecution
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:56:59.310617+00:00
-- url     : https://prove2.me/theorems/62cfe7e3-0ebb-5f7d-bf83-b8f4a965b54f
-- title:
--   Local rollback experiments and a protected atomic freshness service
-- statement:
--   The local transcript model includes every persistent local bit and random-generator state in S; a client chooses future inputs from observed outputs. The separate protected service holds a secret state and a nonrollback natural-number epoch. A request carrying exactly the current epoch atomically performs the reference transition, increases the epoch and returns only that epoch and the allowed output; other requests are rejected without state change. Fixed and adaptive client executions and the corresponding accepted-input reference execution are computed recursively.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C23. Explicit trusted-service model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Mathlib.Data.List.Range
import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
open scoped BigOperators
namespace MindUploadingTheory
def mutLocalTranscript {S I O : Type} (F : S → I → S × O)
    (client : List O → I) : ℕ → S → List O → List O
  | 0, _, _ => []
  | n + 1, s, history =>
    let result := F s (client history)
    result.2 :: mutLocalTranscript F client n result.1 (history ++ [result.2])
def mutFreshStep {S I O : Type} (F : S → I → S × O)
    (state : ℕ × S) (request : ℕ × I) : (ℕ × S) × Option (ℕ × O) :=
  if request.1 = state.1 then
    let result := F state.2 request.2
    ((state.1 + 1, result.1), some (state.1, result.2))
  else (state, none)
def mutFreshRun {S I O : Type} (F : S → I → S × O) :
    (ℕ × S) → List (ℕ × I) → (ℕ × S) × List (Option (ℕ × O))
  | state, [] => (state, [])
  | state, request :: requests =>
    let first := mutFreshStep F state request
    let rest := mutFreshRun F first.1 requests
    (rest.1, first.2 :: rest.2)
def mutFreshInputs {I : Type} : ℕ → List (ℕ × I) → List I
  | _, [] => []
  | epoch, request :: requests =>
    if request.1 = epoch then
      request.2 :: mutFreshInputs (epoch + 1) requests
    else mutFreshInputs epoch requests
def mutReferenceRun {S I O : Type} (F : S → I → S × O) :
    S → List I → S × List O
  | s, [] => (s, [])
  | s, input :: inputs =>
    let first := F s input
    let rest := mutReferenceRun F first.1 inputs
    (rest.1, first.2 :: rest.2)
def mutFreshAdaptive {S I O : Type} (F : S → I → S × O)
    (client : List (Option (ℕ × O)) → ℕ × I) :
    ℕ → (ℕ × S) → List (Option (ℕ × O)) →
      (ℕ × S) × List (Option (ℕ × O))
  | 0, state, _ => (state, [])
  | n + 1, state, history =>
    let first := mutFreshStep F state (client history)
    let rest := mutFreshAdaptive F client n first.1 (history ++ [first.2])
    (rest.1, first.2 :: rest.2)
end MindUploadingTheory


