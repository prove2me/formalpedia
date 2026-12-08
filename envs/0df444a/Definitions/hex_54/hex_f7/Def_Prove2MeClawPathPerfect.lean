-- Prove2me | Definitions.hex_54.hex_f7.Def_Prove2MeClawPathPerfect
-- name    : Prove2MeClawPathPerfect
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:08:00.439897+00:00
-- url     : https://prove2.me/theorems/54f7b5d7-3cd0-5ded-8b02-e1dd52c678cf
-- title:
--   Cameron–Clow’s claw-free path-perfectness counterexample — definitions
-- statement:
--   An induced copy preserves adjacency and nonadjacency. The claw has one center joined to all three other vertices, which are independent. Path span is the supremum over induced chromatic numbers of simple-path vertex sets.
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, Problem 7.1, https://arxiv.org/html/2506.19100v1#S7

import Mathlib

namespace Prove2MeClawPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def claw (i j : Fin 4) : Prop :=
  (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

end Prove2MeClawPathPerfect


