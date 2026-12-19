-- Prove2me | Definitions.hex_6a.hex_3f.Def_P06_MycielskiUnconditionalStepModel
-- name    : P06_MycielskiUnconditionalStepModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T00:27:06.925845+00:00
-- url     : https://prove2.me/theorems/6a3f5577-4a9d-5942-b01e-c29e646dcf51
-- title:
--   Mycielski graph and unconditional chart-lift model
-- statement:
--   The finite Mycielski simple graph constructor and iteration, directed incidence/coverage slots, deleted-color recoloring clauses, and explicit native and zero source lifts.
-- source:
--   Actual OR-recoloring row and same-color edge pullbacks for one Mycielski chart extension.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic

set_option autoImplicit false
noncomputable section
namespace P06MycielskiUnconditionalStep

abbrev P := MvPolynomial Nat (ZMod 2)

def stepRelation {V : Type} (G : SimpleGraph V) :
    (V ⊕ V ⊕ Unit) → (V ⊕ V ⊕ Unit) → Prop
  | Sum.inl v, Sum.inl w => G.Adj v w
  | Sum.inl v, Sum.inr (Sum.inl w) => G.Adj v w
  | Sum.inr (Sum.inl v), Sum.inl w => G.Adj v w
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

def mycielskiGraph {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) :=
  SimpleGraph.fromRel (stepRelation G)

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

abbrev Dart {V : Type} (G : SimpleGraph V) :=
  {p : V × V // G.Adj p.1 p.2}

noncomputable instance dartFintype {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype (Dart G) := by
  classical
  exact Fintype.ofFinite (Dart G)

abbrev Slot {V : Type} (G : SimpleGraph V) (q : Nat) :=
  V ⊕ (Dart G × Fin q)

noncomputable instance slotFintype {V : Type} [Fintype V]
    (G : SimpleGraph V) (q : Nat) : Fintype (Slot G q) := by
  classical
  infer_instance

/-- Symmetry of the second field and irreflexivity are inherited from
`SimpleGraph.fromRel`; these lemmas expose the intended concrete edges. -/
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

/-- Recoloring of a vertex in the chart deleting apex color `a`. -/
def recolor (x s y : P) : P := x + s * y * (1 + x)

def edgeLift (b sb bs aa x y x' y' s s' : P) : P :=
  b + (s * (1 + x)) * sb + (s' * (1 + x')) * bs +
    (y * y' * (1 + x) * (1 + x')) * aa

def rowH (s : P) (ys : List P) : P :=
  (ys.map fun y => 1 + s * y).prod

def rowJ (ys : List P) : P := (ys.map fun y => 1 + y).prod

def rowK (s : P) : List P → P
  | [] => 0
  | y :: ys => y * rowJ ys + (1 + s * y) * rowK s ys

def rowCoverageLift (guard w s F K J Ax Ay E : P) : P :=
  guard * (w * Ax * (K + J) + w * s * F * Ay + s * F * J * E)

def skipColor (a : Nat) {q : Nat} (c : Fin q) : Nat :=
  if c.val < a then c.val else c.val + 1

def rowPairs {V : Type} (q : Nat) (x y : V → Nat → P)
    (a : Nat) (v : V) : List (P × P) :=
  List.ofFn fun c : Fin q => (x v (skipColor a c), y v (skipColor a c))

def rowOld (s : P) (pairs : List (P × P)) : P :=
  (pairs.map fun p => 1 + recolor p.1 s p.2).prod

def rowBase (pairs : List (P × P)) : P :=
  (pairs.map fun p => 1 + p.1).prod

def rowShadowProduct (s : P) (pairs : List (P × P)) : P :=
  rowH s (pairs.map Prod.snd)

def rowCoverageSourceLift (pref w s : P) (pairs : List (P × P))
    (apexShadow : P) : P :=
  rowCoverageLift pref w s (rowBase pairs)
    (rowK s (pairs.map Prod.snd)) (rowJ (pairs.map Prod.snd))
    ((1 + s) * rowBase pairs)
    ((1 + apexShadow) * rowJ (pairs.map Prod.snd)) (w * apexShadow)

def oldClause {V : Type} {G : SimpleGraph V} (q : Nat)
    (x y : V → Nat → P) (a : Nat) : Slot G q → P
  | Sum.inl v => rowOld (x v a) (rowPairs q x y a v)
  | Sum.inr (e, c) =>
      recolor (x e.1.1 (skipColor a c)) (x e.1.1 a)
          (y e.1.1 (skipColor a c)) *
        recolor (x e.1.2 (skipColor a c)) (x e.1.2 a)
          (y e.1.2 (skipColor a c))

def guardPrefix (w : Nat → P) (a : Nat) : P :=
  ∏ d ∈ Finset.range a, (1 + w d)

def apexGuard (w : Nat → P) (a : Nat) : P := w a * guardPrefix w a

def apexCoverage (q : Nat) (w : Nat → P) : P :=
  ∏ a ∈ Finset.range q, (1 + w a)

def guardSum (q : Nat) (w : Nat → P) : P :=
  ∑ a ∈ Finset.range q, apexGuard w a

def vertexLift (q : Nat) (w : Nat → P) {V : Type}
    (x y : V → Nat → P) (a : Nat) (v : V) : P :=
  rowCoverageSourceLift (guardPrefix w a) (w a) (x v a)
    (rowPairs q x y a v) (y v a)

def graphEdgeLift {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat)
    (e : Dart G) (c : Fin q) : P :=
  apexGuard w a * edgeLift
    (x e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
    (y e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
    (x e.1.1 (skipColor a c) * y e.1.2 (skipColor a c))
    (x e.1.1 a * x e.1.2 a)
    (x e.1.1 (skipColor a c)) (y e.1.1 (skipColor a c))
    (x e.1.2 (skipColor a c)) (y e.1.2 (skipColor a c))
    (x e.1.1 a) (x e.1.2 a)

def newClauseLift {V : Type} {G : SimpleGraph V} (q : Nat)
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) : Slot G q → P
  | Sum.inl v => vertexLift q w x y a v
  | Sum.inr (e, c) => graphEdgeLift w x y a e c

def zeroClauseLift {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) : Slot G q → P
  | Sum.inl v =>
      rowCoverageLift (guardPrefix w a) (w a) (x v a)
        (rowBase (rowPairs q x y a v))
        (rowK (x v a) ((rowPairs q x y a v).map Prod.snd))
        (rowJ ((rowPairs q x y a v).map Prod.snd)) 0 0 0
  | Sum.inr (e, c) =>
      apexGuard w a * edgeLift 0 0 0 0
        (x e.1.1 (skipColor a c)) (y e.1.1 (skipColor a c))
        (x e.1.2 (skipColor a c)) (y e.1.2 (skipColor a c))
        (x e.1.1 a) (x e.1.2 a)

def composedCertificate {q : Nat} {ι : Type} [Fintype ι]
    (apexSource : P) (Q newClause : Nat → ι → P) : P :=
  apexSource + ∑ a ∈ Finset.range q, ∑ i : ι, Q a i * newClause a i

end P06MycielskiUnconditionalStep
end


