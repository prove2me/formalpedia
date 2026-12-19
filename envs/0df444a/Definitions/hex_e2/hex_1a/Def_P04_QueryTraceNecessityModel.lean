-- Prove2me | Definitions.hex_e2.hex_1a.Def_P04_QueryTraceNecessityModel
-- name    : P04_QueryTraceNecessityModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:24:57.940327+00:00
-- url     : https://prove2.me/theorems/e21ad730-37ee-5941-9c3a-23450cc58107
-- title:
--   Evaluation and query traces of finite deterministic Boolean decision trees
-- statement:
--   A tree has Boolean leaves and binary queries at natural-number addresses. An input supplies a Boolean answer at every address. Evaluation returns the selected leaf bit; the trace lists visited addresses in order, including repetitions. The joint statement concerns agreement and sensitivity on a fixed baseline run.
-- source:
--   P04 deterministic query witness: TraceNecessity.traceAgreement, necessaryAddress and allSensitiveAddresses.

import Lean
namespace TraceNecessity

inductive Tree where
  | leaf (bit : Bool)
  | query (address : Nat) (yes no : Tree)

def eval (s : Nat → Bool) : Tree → Bool
  | .leaf bit => bit
  | .query a y n => if s a then eval s y else eval s n

def trace (s : Nat → Bool) : Tree → List Nat
  | .leaf _ => []
  | .query a y n => a :: (if s a then trace s y else trace s n)

def Statement : Prop :=
  (∀ (t : Tree) (s u : Nat → Bool),
    (∀ a, a ∈ trace s t → s a = u a) → eval s t = eval u t) ∧
  (∀ (t : Tree) (s u : Nat → Bool) (a : Nat),
    (∀ b, b ≠ a → s b = u b) → eval s t ≠ eval u t → a ∈ trace s t) ∧
  (∀ (t : Tree) (s : Nat → Bool) (as : List Nat),
    (∀ a, a ∈ as → ∃ u, (∀ b, b ≠ a → s b = u b) ∧ eval s t ≠ eval u t) →
    ∀ a, a ∈ as → a ∈ trace s t)

end TraceNecessity


