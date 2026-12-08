-- Prove2me | Definitions.hex_a8.hex_28.Def_Prove2MeTwoKTwoPathPerfect
-- name    : Prove2MeTwoKTwoPathPerfect
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:08:37.943485+00:00
-- url     : https://prove2.me/theorems/a828ed1b-1382-5618-bbb1-add22957863c
-- title:
--   Cameron–Clow path-perfectness counterfamilies for two forbidden subgraphs — definitions
-- statement:
--   An induced copy preserves adjacency and nonadjacency. Two edges joins 0 to 1 and 2 to 3 only. Five-path joins consecutive numbers in a five-element ordered vertex set. Path span takes induced chromatic numbers of all simple-path vertex sets.
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, 2K₂-free clause of Conjecture 7.3 and Conjecture 7.4, https://arxiv.org/html/2506.19100v1#S7

import Mathlib

namespace Prove2MeTwoKTwoPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def twoEdges (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)

def fivePath (i j : Fin 5) : Prop :=
  Nat.dist i.val j.val = 1

end Prove2MeTwoKTwoPathPerfect


