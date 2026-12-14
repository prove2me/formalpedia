-- Prove2me | Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier
-- name    : AirrOpenTuzaFrontier
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-14T06:18:46.610344+00:00
-- url     : https://prove2.me/theorems/e53c00cd-2994-5771-9745-cf54ba4a8557
-- title:
--   Finite Simple Graphs, Edge-Disjoint Triangle Packings, and Triangle Covers for Tuza's Conjecture
-- statement:
--   Standalone Lean 4.33.1 definitions of finite simple graphs `SimpleGraph n`, canonical undirected edges `Edge n`, triangles `Triangle n`, edge-disjoint triangle packings `isPacking G P`, triangle-hitting edge covers `isCover G C`, and the complete graph `completeGraph n`.
--
--   **Formalization Note** Open-frontier challenge extending AIRR.SCIENCE record [`ARR-2026-44H4743DA58AGA2Q`](https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-44H4743DA58AGA2Q, https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ (definitions)

namespace AirrOpenTuzaFrontier

/-- Finite simple graph on vertex set Fin n. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Undirected canonical edge {u, v} with u < v. -/
structure Edge (n : Nat) where
  u : Fin n
  v : Fin n
  hlt : u.val < v.val
  deriving DecidableEq

/-- Canonical triangle {a, b, c} with a < b < c. -/
structure Triangle (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  hab : a.val < b.val
  hbc : b.val < c.val
  deriving DecidableEq

def isEdge {n : Nat} (G : SimpleGraph n) (e : Edge n) : Prop :=
  G.adj e.u e.v = true

def isTriangle {n : Nat} (G : SimpleGraph n) (t : Triangle n) : Prop :=
  G.adj t.a t.b = true ∧ G.adj t.b t.c = true ∧ G.adj t.a t.c = true

def triEdges {n : Nat} (t : Triangle n) : List (Edge n) :=
  [⟨t.a, t.b, t.hab⟩, ⟨t.b, t.c, t.hbc⟩, ⟨t.a, t.c, Nat.lt_trans t.hab t.hbc⟩]

def edgeDisjoint {n : Nat} (t1 t2 : Triangle n) : Prop :=
  ∀ e ∈ triEdges t1, e ∉ triEdges t2

/-- An edge-disjoint triangle packing in G. -/
def isPacking {n : Nat} (G : SimpleGraph n) (P : List (Triangle n)) : Prop :=
  (∀ t ∈ P, isTriangle G t) ∧ P.Pairwise edgeDisjoint

/-- A triangle-hitting edge set (triangle cover) in G. -/
def isCover {n : Nat} (G : SimpleGraph n) (C : List (Edge n)) : Prop :=
  (∀ e ∈ C, isEdge G e) ∧
  (∀ t : Triangle n, isTriangle G t → ∃ e ∈ triEdges t, e ∈ C)

/-- The complete graph K_n. -/
def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := u != v
  symm u v := by
    cases h : (u == v)
    · have h1 : (v == u) = false := by
        by_cases heq : u = v
        · subst heq; simp at h
        · simp [BEq.beq]; omega
      simp [bne, h, h1]
    · have heq : u = v := eq_of_beq h
      subst heq; simp [bne]
  loopless u := by simp [bne]

end AirrOpenTuzaFrontier


