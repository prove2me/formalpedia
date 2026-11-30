-- Prove2me | Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
-- name    : ErdosPaperI_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:44:33.707122+00:00
-- url     : https://prove2.me/theorems/f4c63229-9a49-501f-b5fe-d6599fdc46e8
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace ErdosPaperI
open scoped BigOperators
open Classical Finset
structure Split where
  p : ℕ
  ι : Type
  fι : Fintype ι
  N : ι → Finset (Fin p)
attribute [instance] Split.fι
namespace Split
variable (G : Split)
def n : ℕ := G.p + Fintype.card G.ι
def edgeCount : ℕ := Nat.choose G.p 2 + ∑ v : G.ι, (G.N v).card
abbrev Edge (G : Split) : Type :=
  {e : Fin G.p × Fin G.p // e.1 < e.2} ⊕ {e : G.ι × Fin G.p // e.2 ∈ G.N e.1}
abbrev Triangle (G : Split) : Type :=
  {t : Fin G.p × Fin G.p × Fin G.p // t.1 < t.2.1 ∧ t.2.1 < t.2.2} ⊕
  {t : G.ι × Fin G.p × Fin G.p // t.2.1 < t.2.2 ∧ t.2.1 ∈ G.N t.1 ∧ t.2.2 ∈ G.N t.1}
def edgeMem : Edge G → Triangle G → Prop
  | Sum.inl ⟨(i, j), _⟩, Sum.inl ⟨(a, b, c), _⟩ =>
      (i = a ∧ j = b) ∨ (i = a ∧ j = c) ∨ (i = b ∧ j = c)
  | Sum.inl ⟨(i, j), _⟩, Sum.inr ⟨(_, x, y), _⟩ => i = x ∧ j = y
  | Sum.inr _,           Sum.inl _            => False
  | Sum.inr ⟨(v, x), _⟩, Sum.inr ⟨(w, y, z), _⟩ => v = w ∧ (x = y ∨ x = z)
def FeasiblePacking (w : Triangle G → ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧
    ∀ e : Edge G, ∑ T ∈ Finset.univ.filter (fun T => edgeMem G e T), w T ≤ 1
def packingValues : Set ℝ := {s | ∃ w, FeasiblePacking G w ∧ s = ∑ T, w T}
noncomputable def nu3star : ℝ := sSup (packingValues G)
noncomputable def Phi : ℝ := (G.edgeCount : ℝ) - 2 * nu3star G
end Split
structure SplitPartition {V : Type*} (G : SimpleGraph V) where
  clique : Set V
  independent : Set V
  isClique : G.IsClique clique
  isIndepSet : G.IsIndepSet independent
  disjoint : Disjoint clique independent
  cover : clique ∪ independent = Set.univ
def IsSplit {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (SplitPartition G)
def edgesIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t
def IsFracTrianglePacking {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Finset V → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3 with e ∈ edgesIn G t, w t ≤ 1
noncomputable def fracPackingNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sSup {s | ∃ w, IsFracTrianglePacking G w ∧ s = ∑ t ∈ G.cliqueFinset 3, w t}
def Split.toLib (G : Split) : PaperI.Split := ⟨G.p, G.ι, G.fι, G.N⟩
end ErdosPaperI
namespace FiniteLPDuality
end FiniteLPDuality


