-- Prove2me | Definitions.hex_d2.hex_9b.Def_Prove2MeGyarfasNearlyBipartiteFiniteReduction
-- name    : Prove2MeGyarfasNearlyBipartiteFiniteReduction
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:13:55.278482+00:00
-- url     : https://prove2.me/theorems/d29bef44-9011-59e2-b918-b643ddec7cbb
-- title:
--   A 330-vertex reduction for Gyárfás’s nearly bipartite graph conjecture — definitions
-- statement:
--   Nearly bipartite means every set of twice t vertices contains an independent subset of t vertices. Deleting up to five vertices means the remaining induced graph admits an ordinary proper two-coloring.
-- source:
--   Gyárfás, Conjecture 1 and Theorem 1, https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i1r8

import Mathlib

namespace Prove2MeGyarfasNearlyBipartiteFiniteReduction

def Independent {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def NearlyBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ t : ℕ, ∀ S : Finset V, S.card=2*t →
    ∃ T : Finset V, T ⊆ S ∧ T.card=t ∧ Independent G T

def DeleteFive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : Finset V, D.card ≤ 5 ∧ ∃ col : V → Bool,
    ∀ u v, u ∉ D → v ∉ D → G.Adj u v → col u ≠ col v

end Prove2MeGyarfasNearlyBipartiteFiniteReduction


