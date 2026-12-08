-- Prove2me | Definitions.hex_ed.hex_49.Def_Prove2MeCircularMinusEdges
-- name    : Prove2MeCircularMinusEdges
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:13:38.859621+00:00
-- url     : https://prove2.me/theorems/ed4907a1-dba5-5bd3-8697-d9a1003e4364
-- title:
--   Exact circular index of the eleven-vertex complete graph minus two disjoint edges — definitions
-- statement:
--   An admissible radius r is at least one. A circular edge coloring assigns each edge a real number in [0,r). Two distinct edges sharing a vertex must have absolute color difference between 1 and r−1. The index is the infimum of admissible radii. The graph contains all unordered distinct vertex pairs outside the deleted edge set.
-- source:
--   Mazák and Zrubák, Section 8 degree-gap question; written proof Part C, Conjecture H, https://arxiv.org/html/2603.08822v1#S8

import Mathlib

namespace Prove2MeCircularMinusEdges

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def deleted (n : ℕ) (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ s(x,y) ∉ F
  symm := ⟨by intro x y h; simpa only [ne_comm, Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Prove2MeCircularMinusEdges


