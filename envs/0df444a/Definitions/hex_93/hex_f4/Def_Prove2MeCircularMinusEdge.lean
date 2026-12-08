-- Prove2me | Definitions.hex_93.hex_f4.Def_Prove2MeCircularMinusEdge
-- name    : Prove2MeCircularMinusEdge
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:13:10.29693+00:00
-- url     : https://prove2.me/theorems/93f493fe-c71a-5d99-a5dd-b63121ccb9ce
-- title:
--   Mazák–Zrubák conjecture on complete graphs minus an edge — definitions
-- statement:
--   An admissible radius r is at least one. A circular edge coloring assigns each edge a real number in [0,r). Two distinct edges sharing a vertex must have absolute color difference between 1 and r−1. The index is the infimum of admissible radii. The graph contains all unordered distinct vertex pairs outside the deleted edge set.
-- source:
--   Mazák and Zrubák, Conjecture 2, https://arxiv.org/html/2603.08822v1#S8

import Mathlib

namespace Prove2MeCircularMinusEdge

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

end Prove2MeCircularMinusEdge


