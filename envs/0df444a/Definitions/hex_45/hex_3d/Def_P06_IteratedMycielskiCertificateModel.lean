-- Prove2me | Definitions.hex_45.hex_3d.Def_P06_IteratedMycielskiCertificateModel
-- name    : P06_IteratedMycielskiCertificateModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T02:22:49.345372+00:00
-- url     : https://prove2.me/theorems/453d9c21-1f17-5c9d-9f43-0519feff57c3
-- title:
--   Iterated Mycielski slot-certificate model
-- statement:
--   Self-contained Mycielski graph/slot clauses, the explicit K₂ one-color base, and the all-stage certificate existence predicate.
-- source:
--   Explicit K₂ certificate, actual-slot one-step transfer, and induction on the recursively defined graph family.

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
def coverageClause {V : Type} (q : Nat) (x : V → Fin q → P) (v : V) : P :=
  ∏ c : Fin q, (1 + x v c)

def edgeClause {V : Type} {G : SimpleGraph V} {q : Nat}
    (x : V → Fin q → P) (e : Dart G) (c : Fin q) : P :=
  x e.1.1 c * x e.1.2 c

def slotClause {V : Type} {G : SimpleGraph V} (q : Nat)
    (x : V → Fin q → P) : Slot G q → P
  | Sum.inl v => coverageClause q x v
  | Sum.inr (e, c) => edgeClause x e c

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

def skipColorFin {q : Nat} (a : Fin (q + 1)) (c : Fin q) : Fin (q + 1) :=
  ⟨skipColor a.val c, by dsimp [skipColor]; split <;> omega⟩

def targetColor {V : Type} {q : Nat} (w : Nat → P)
    (x y : V → Nat → P) :
    (V ⊕ V ⊕ Unit) → Fin (q + 1) → P
  | Sum.inl v, c => x v c.val
  | Sum.inr (Sum.inl v), c => y v c.val
  | Sum.inr (Sum.inr _), c => w c.val

def baseDart {V : Type} {G : SimpleGraph V} (e : Dart G) :
    Dart (mycielskiGraph G) :=
  ⟨(Sum.inl e.1.1, Sum.inl e.1.2), mycielski_original_edge G e.2⟩

def shadowBaseDart {V : Type} {G : SimpleGraph V} (e : Dart G) :
    Dart (mycielskiGraph G) :=
  ⟨(Sum.inr (Sum.inl e.1.1), Sum.inl e.1.2),
    SimpleGraph.Adj.symm
      (mycielski_cross_edge G (SimpleGraph.Adj.symm e.2))⟩

def baseShadowDart {V : Type} {G : SimpleGraph V} (e : Dart G) :
    Dart (mycielskiGraph G) :=
  ⟨(Sum.inl e.1.1, Sum.inr (Sum.inl e.1.2)),
    mycielski_cross_edge G e.2⟩

def apexShadowDart {V : Type} (G : SimpleGraph V) (v : V) :
    Dart (mycielskiGraph G) :=
  ⟨(Sum.inr (Sum.inr ()), Sum.inr (Sum.inl v)),
    mycielski_apex_shadow_edge G v⟩

def targetBaseCoverage {V : Type} {G : SimpleGraph V} {q : Nat} (v : V) :
    Slot (mycielskiGraph G) (q + 1) := Sum.inl (Sum.inl v)

def targetShadowCoverage {V : Type} {G : SimpleGraph V} {q : Nat} (v : V) :
    Slot (mycielskiGraph G) (q + 1) :=
  Sum.inl (Sum.inr (Sum.inl v))

def targetApexCoverage {V : Type} {G : SimpleGraph V} {q : Nat} :
    Slot (mycielskiGraph G) (q + 1) :=
  Sum.inl (Sum.inr (Sum.inr ()))

def targetApexShadowEdge {V : Type} {G : SimpleGraph V} {q : Nat}
    (v : V) (a : Fin (q + 1)) : Slot (mycielskiGraph G) (q + 1) :=
  Sum.inr (apexShadowDart G v, a)

def targetBaseEdge {V : Type} {G : SimpleGraph V} {q : Nat}
    (e : Dart G) (c : Fin (q + 1)) : Slot (mycielskiGraph G) (q + 1) :=
  Sum.inr (baseDart e, c)

def targetShadowBaseEdge {V : Type} {G : SimpleGraph V} {q : Nat}
    (e : Dart G) (c : Fin (q + 1)) : Slot (mycielskiGraph G) (q + 1) :=
  Sum.inr (shadowBaseDart e, c)

def targetBaseShadowEdge {V : Type} {G : SimpleGraph V} {q : Nat}
    (e : Dart G) (c : Fin (q + 1)) : Slot (mycielskiGraph G) (q + 1) :=
  Sum.inr (baseShadowDart e, c)

def targetSourceTerm {ι : Type} [DecidableEq ι] (j₀ : ι) (c : P) : ι → P :=
  fun j => if j = j₀ then c else 0

noncomputable def targetCoefficient {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Fin (q + 1))
    (i : Slot G q) (j : Slot (mycielskiGraph G) (q + 1)) : P := by
  classical
  exact match i with
  | Sum.inl v =>
      let pairs := rowPairs q x y a.val v
      let F := rowBase pairs
      let J := rowJ (pairs.map Prod.snd)
      let K := rowK (x v a.val) (pairs.map Prod.snd)
      targetSourceTerm (targetBaseCoverage v) (apexGuard w a.val * (K + J)) j +
      targetSourceTerm (targetShadowCoverage v) (apexGuard w a.val * x v a.val * F) j +
      targetSourceTerm (targetApexShadowEdge v a)
        (guardPrefix w a.val * x v a.val * F * J) j
  | Sum.inr (e, c) =>
      let k := skipColorFin a c
      let l := e.1.1
      let r := e.1.2
      let xl := x l k.val
      let xr := x r k.val
      let yl := y l k.val
      let yr := y r k.val
      targetSourceTerm (targetBaseEdge e k) (apexGuard w a.val) j +
      targetSourceTerm (targetShadowBaseEdge e k)
        (apexGuard w a.val * x l a.val * (1 + xl)) j +
      targetSourceTerm (targetBaseShadowEdge e k)
        (apexGuard w a.val * x r a.val * (1 + xr)) j +
      targetSourceTerm (targetBaseEdge e a)
        (apexGuard w a.val * yl * yr * (1 + xl) * (1 + xr)) j

def targetSlotClause {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) :
    Slot (mycielskiGraph G) (q + 1) → P :=
  slotClause (q + 1) (targetColor w x y)

noncomputable def targetLinearLift {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P)
    (x y : V → Nat → P) (a : Fin (q + 1)) (i : Slot G q) : P := by
  classical
  exact ∑ j : Slot (mycielskiGraph G) (q + 1),
    targetCoefficient w x y a i j * targetSlotClause w x y j

noncomputable def accumulatedTargetCoefficient {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P) (x y : V → Nat → P)
    (Q : Nat → Slot G q → P) (a : Fin (q + 1))
    (j : Slot (mycielskiGraph G) (q + 1)) : P := by
  classical
  exact (if a.val = 0 ∧ j = targetApexCoverage then 1 else 0) +
    ∑ i : Slot G q, Q a.val i * targetCoefficient w x y a i j

def targetCertificate {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (Q : Nat → Slot G q → P) : P :=
  ∑ a : Fin (q + 1), ∑ j : Slot (mycielskiGraph G) (q + 1),
    accumulatedTargetCoefficient w x y Q a j * targetSlotClause w x y j

def targetZeroCertificate {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (Q : Nat → Slot G q → P) : P :=
  ∑ a : Fin (q + 1), ∑ j : Slot (mycielskiGraph G) (q + 1),
    accumulatedTargetCoefficient w x y Q a j * 0

def composedCertificate {q : Nat} {ι : Type} [Fintype ι]
    (apexSource : P) (Q newClause : Nat → ι → P) : P :=
  apexSource + ∑ a ∈ Finset.range q, ∑ i : ι, Q a i * newClause a i

def k2Graph : SimpleGraph (Fin 2) :=
  SimpleGraph.fromRel (fun v w : Fin 2 => v ≠ w)

noncomputable def k2ForwardDart : Dart k2Graph :=
  ⟨((0 : Fin 2), (1 : Fin 2)), by
    rw [k2Graph, SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl (by decide)⟩⟩

def k2Recolor (x y : Fin 2 → Nat → P) (a : Nat) (v : Fin 2) : P :=
  recolor (x v (skipColor a (0 : Fin 1))) (x v a)
    (y v (skipColor a (0 : Fin 1)))

noncomputable def k2OldCoefficients (x y : Fin 2 → Nat → P) :
    Nat → Slot k2Graph 1 → P := by
  classical
  exact fun a i =>
    targetSourceTerm (Sum.inl (0 : Fin 2)) 1 i +
      targetSourceTerm (Sum.inl (1 : Fin 2)) (k2Recolor x y a 0) i +
      targetSourceTerm (Sum.inr (k2ForwardDart, (0 : Fin 1))) 1 i

def HasSlotCert {V : Type} [Fintype V] (G : SimpleGraph V) (q : Nat) : Prop :=
  ∃ C : (V → Fin q → P) → Slot G q → P,
    ∀ u : V → Fin q → P,
      (∑ i : Slot G q, C u i * slotClause q u i) = 1

end P06MycielskiUnconditionalStep
end


