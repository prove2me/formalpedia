-- Prove2me | Definitions.hex_58.hex_97.Def_Prove2MeCircularUpperHalfCirculants
-- name    : Prove2MeCircularUpperHalfCirculants
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:14:03.32037+00:00
-- url     : https://prove2.me/theorems/589738c4-25ef-5af8-a743-fd919d81d80e
-- title:
--   Highly connected circulants with upper-half circular chromatic index — definitions
-- statement:
--   An admissible radius r is at least one. A circular edge coloring assigns each edge a real number in [0,r). Two distinct edges sharing a vertex must have absolute color difference between 1 and r−1. The index is the infimum of admissible radii. Each allowed length gives both orientations of the cyclic difference. Regularity counts distinct neighbors. Vertex connectivity uses the actual induced graph after deleting any set of fewer than d vertices.
-- source:
--   Mazák and Zrubák, Section 8, Problems 6 and 7, denominators three and four, https://arxiv.org/html/2603.08822v1#S8

import Mathlib

namespace Prove2MeCircularUpperHalfCirculants

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def Cayley (n : ℕ) (S : ℕ → Prop) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ ∃ s : ℕ, S s ∧ ((s : ZMod n)=x-y ∨ (s : ZMod n)=y-x)
  symm := ⟨by intro x y h; simpa only [ne_comm, or_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Regular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Set.ncard (G.neighborSet v)=d

def Resilient {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ T : Finset V, T.card < d → (G.induce ((T : Set V)ᶜ)).Connected

end Prove2MeCircularUpperHalfCirculants


