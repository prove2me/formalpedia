-- Prove2me | Definitions.hex_c9.hex_56.Def_Prove2MeCoDiamondPathPerfect
-- name    : Prove2MeCoDiamondPathPerfect
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:08:16.015126+00:00
-- url     : https://prove2.me/theorems/c956666c-239e-5057-8f8e-664b2799c5f5
-- title:
--   Cameron–Clow co-diamond-free graphs are path-perfect — definitions
-- statement:
--   An induced copy preserves both edges and nonedges under an injection. Path span is the supremum of induced chromatic numbers over all simple paths. The co-diamond pattern has a single edge and two isolated vertices.
-- source:
--   Cameron and Clow, arXiv:2506.19100v1, Conjecture 7.3 and §1.2, https://arxiv.org/html/2506.19100v1#S7

import Mathlib

namespace Prove2MeCoDiamondPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def coDiamond (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

end Prove2MeCoDiamondPathPerfect


