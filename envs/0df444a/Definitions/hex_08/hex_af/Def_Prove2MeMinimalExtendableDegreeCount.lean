-- Prove2me | Definitions.hex_08.hex_af.Def_Prove2MeMinimalExtendableDegreeCount
-- name    : Prove2MeMinimalExtendableDegreeCount
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:54.465065+00:00
-- url     : https://prove2.me/theorems/08aff26d-2ff1-547c-ae80-ab00c6d771bd
-- title:
--   Mallik–Diwan–Kothari degree-count counterfamilies for all k≥3 — definitions
-- statement:
--   A k-extendable graph is connected, has enough vertices and has a k-edge matching, and extends each such matching to a spanning perfect matching. In the minimal case deleting any edge destroys extendability.
-- source:
--   Mallik, Diwan and Kothari, Extremal minimal bipartite matching covered graphs, Conjecture 8.9, https://arxiv.org/html/2404.06445v3#S8.SS1

import Mathlib

namespace Prove2MeMinimalExtendableDegreeCount

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ color : Fin n → Bool, ∀ x y, G.Adj x y → color x ≠ color y

def Extendable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  G.Connected ∧ 2*k+2 ≤ n ∧
  (∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k) ∧
  ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard = k →
    ∃ P : G.Subgraph, P.IsPerfectMatching ∧ M ≤ P

def MinimalExtendable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  Extendable G k ∧ ∀ e ∈ G.edgeSet, ¬ Extendable (G.deleteEdges {e}) k

noncomputable def degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => G.degree v = d)).card

end Prove2MeMinimalExtendableDegreeCount


