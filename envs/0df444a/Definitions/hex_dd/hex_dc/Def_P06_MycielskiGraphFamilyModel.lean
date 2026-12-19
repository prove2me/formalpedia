-- Prove2me | Definitions.hex_dd.hex_dc.Def_P06_MycielskiGraphFamilyModel
-- name    : P06_MycielskiGraphFamilyModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T00:11:28.939199+00:00
-- url     : https://prove2.me/theorems/dddcda17-f73b-5561-a6d9-152132a6334b
-- title:
--   Finite Mycielski graph family and slot clauses
-- statement:
--   The finite simple Mycielski graph constructor on V ⊕ V ⊕ Unit, recursive graph/vertex families, directed edge-incidence slot types, and F2 one-hot coverage/same-color edge clauses.
-- source:
--   Conditional finite graph-slot certificate transfer under the Mycielski apex decomposition.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

set_option autoImplicit false
noncomputable section
namespace P06MycielskiGraphFamily

abbrev P := MvPolynomial Nat (ZMod 2)

/-- Ordered edge patterns used before SimpleGraph symmetrization. -/
def stepRelation {V : Type} (G : SimpleGraph V) :
    (V ⊕ V ⊕ Unit) → (V ⊕ V ⊕ Unit) → Prop
  | Sum.inl v, Sum.inl w => G.Adj v w
  | Sum.inl v, Sum.inr (Sum.inl w) => G.Adj v w
  | Sum.inr (Sum.inl v), Sum.inl w => G.Adj v w
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

/-- The Mycielski graph: original vertices, shadow copies, and one apex.
Old edges remain among originals, each old edge joins an original to the
opposite shadow, and the apex joins every shadow. -/
def mycielskiGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) :=
  SimpleGraph.fromRel (stepRelation G)

theorem mycielski_original_edge {V : Type} (G : SimpleGraph V)
    {v w : V} (h : G.Adj v w) :
    (mycielskiGraph G).Adj (Sum.inl v) (Sum.inl w) := by
  rw [mycielskiGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun heq => h.ne (Sum.inl.inj heq), Or.inl h⟩

theorem mycielski_cross_edge {V : Type} (G : SimpleGraph V)
    {v w : V} (h : G.Adj v w) :
    (mycielskiGraph G).Adj (Sum.inl v) (Sum.inr (Sum.inl w)) := by
  rw [mycielskiGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl h⟩

theorem mycielski_apex_shadow_edge {V : Type} (G : SimpleGraph V) (v : V) :
    (mycielskiGraph G).Adj (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl v)) := by
  rw [mycielskiGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl trivial⟩

def iterateVertices (V : Type) : Nat → Type
  | 0 => V
  | t + 1 => iterateVertices V t ⊕ iterateVertices V t ⊕ Unit

def iterateGraph {V : Type} (G : SimpleGraph V) :
    (t : Nat) → SimpleGraph (iterateVertices V t)
  | 0 => G
  | t + 1 => mycielskiGraph (iterateGraph G t)

instance iterateVerticesFintype {V : Type} [Fintype V] (t : Nat) :
    Fintype (iterateVertices V t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype V)
  | succ t ih =>
      haveI : Fintype (iterateVertices V t) := ih
      exact inferInstanceAs
        (Fintype (iterateVertices V t ⊕ (iterateVertices V t ⊕ Unit)))

theorem iterateVertices_card {V : Type} [Fintype V] (t : Nat) :
    Fintype.card (iterateVertices V t) + 1 =
      (Fintype.card V + 1) * 2 ^ t := by
  induction t with
  | zero =>
      change Fintype.card V + 1 = (Fintype.card V + 1) * 2 ^ 0
      simp
  | succ t ih =>
      change Fintype.card
          (iterateVertices V t ⊕ (iterateVertices V t ⊕ Unit)) + 1 =
        (Fintype.card V + 1) * 2 ^ (t + 1)
      simp only [Fintype.card_sum, Fintype.card_unit, Nat.pow_succ]
      have hmul :
          (Fintype.card V + 1) * (2 ^ t * 2) =
            2 * ((Fintype.card V + 1) * 2 ^ t) := by ring
      rw [hmul, ← ih]
      omega

/-- Directed incidence slots avoid choosing an orientation convention for
undirected edges; symmetric edges simply have two indexed incidences. -/
abbrev Dart {V : Type} (G : SimpleGraph V) :=
  {p : V × V // G.Adj p.1 p.2}

abbrev Slot {V : Type} (G : SimpleGraph V) (q : Nat) :=
  V ⊕ (Dart G × Fin q)
noncomputable instance dartFintype {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype (Dart G) := by
  classical
  exact Fintype.ofFinite (Dart G)

noncomputable instance slotFintype {V : Type} [Fintype V]
    (G : SimpleGraph V) (q : Nat) : Fintype (Slot G q) := by
  classical
  infer_instance

/-- The one-hot coverage clause at a vertex. -/
def coverageClause {V : Type} (q : Nat) (x : V → Fin q → P) (v : V) : P :=
  ∏ c : Fin q, (1 + x v c)

/-- Same-color edge clause, indexed by a directed incidence and a color. -/
def edgeClause {V : Type} {G : SimpleGraph V} {q : Nat} (x : V → Fin q → P)
    (e : Dart G) (c : Fin q) : P := x e.1.1 c * x e.1.2 c

def slotClause {V : Type} {G : SimpleGraph V} (q : Nat)
    (x : V → Fin q → P) : Slot G q → P
  | Sum.inl v => coverageClause q x v
  | Sum.inr (e, c) => edgeClause x e c

def slotCertificate {V : Type} [Fintype V] {G : SimpleGraph V} (q : Nat)
    (Q : Slot G q → P) (x : V → Fin q → P) : P :=
  ∑ i : Slot G q, Q i * slotClause q x i

/-- Ordered first-true apex guards for one extension layer. -/
def guardPrefix (w : Nat → P) (a : Nat) : P :=
  ∏ d ∈ Finset.range a, (1 + w d)

def apexGuard (w : Nat → P) (a : Nat) : P := w a * guardPrefix w a

def apexCoverage (q : Nat) (w : Nat → P) : P :=
  ∏ a ∈ Finset.range q, (1 + w a)

def guardSum (q : Nat) (w : Nat → P) : P :=
  ∑ a ∈ Finset.range q, apexGuard w a

def composedCertificate {q : Nat} {ι : Type} [Fintype ι]
    (apexSource : P) (Q newClause : Nat → ι → P) : P :=
  apexSource + ∑ a ∈ Finset.range q, ∑ i : ι, Q a i * newClause a i

end P06MycielskiGraphFamily
end


