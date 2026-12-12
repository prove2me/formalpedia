-- Prove2me | Definitions.hex_88.hex_07.Def_P06WidePair
-- name    : P06WidePair
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:18:53.989738+00:00
-- url     : https://prove2.me/theorems/8807cfb8-3b54-5d24-bddb-8b022426a07a
-- title:
--   Two blocks of variables with all cross clauses and two long clauses
-- statement:
--   Each block must contain a zero; every cross pair must contain a one. Record the cross-clause incidence subgraph by its subdivision vertices and its rooted tree decompositions through the topmost occurrence of each vertex. Arithmetic formulas use independent original variables and clause slots.
-- source:
--   P06 two-block construction, 12 December 2026 at 07:55 UTC.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin

namespace P06WidePair

abbrev Assignment (m : Nat) := (Fin m → Bool) × (Fin m → Bool)

def CrossClause {m : Nat} (a : Assignment m) (i j : Fin m) : Prop :=
  a.1 i = true ∨ a.2 j = true

def LeftClause {m : Nat} (a : Assignment m) : Prop :=
  ∃ i, a.1 i = false

def RightClause {m : Nat} (a : Assignment m) : Prop :=
  ∃ j, a.2 j = false

def Satisfies {m : Nat} (a : Assignment m) : Prop :=
  (∀ i j, CrossClause a i j) ∧ LeftClause a ∧ RightClause a


abbrev Slot (m : ℕ) := Bool ⊕ (Fin m × Fin m)
abbrev Input (m : ℕ) := (Bool × Fin m) ⊕ Slot m

/-- A division-free formula; binary additions and multiplications are counted,
    not input leaves. False and true distinguish the two long clauses. -/
inductive Expr (m : ℕ) where
  | zero | one
  | var : Input m → Expr m
  | add : Expr m → Expr m → Expr m
  | mul : Expr m → Expr m → Expr m

namespace Expr
variable {m n : ℕ}

def eval {R : Type} [CommRing R] (x : Input m → R) : Expr m → R
  | zero => 0
  | one => 1
  | var i => x i
  | add f g => eval x f + eval x g
  | mul f g => eval x f * eval x g

def gates : Expr m → ℕ
  | zero | one | var _ => 0
  | add f g | mul f g => gates f + gates g + 1

def deg : Expr m → ℕ
  | zero | one => 0
  | var _ => 1
  | add f g => max (deg f) (deg g)
  | mul f g => deg f + deg g

def product : {k : ℕ} → (Fin k → Expr m) → Expr m
  | 0, _ => one
  | _+1, f => mul (f 0) (product fun i => f i.succ)

/-- Horner form of the sum of prefix products times the corresponding slots. -/
def horner : {k : ℕ} → (Fin k → Expr m) → (Fin k → Expr m) → Expr m
  | 0, _, _ => zero
  | _+1, f, z => add (z 0) (mul (f 0) (horner (fun i => f i.succ) fun i => z i.succ))

def inputs (s : Bool) (i : Fin m) : Expr m := var (.inl (s,i))
def certificate (m : ℕ) : Expr m :=
  add (add (var (.inr (.inl false)))
    (mul (add one (product (inputs false))) (var (.inr (.inl true)))))
    (horner (inputs false) fun i =>
      horner (inputs true) fun j => var (.inr (.inr (i,j))))

def assignment {R : Type} (x y : Fin m → R) (z : Slot m → R) : Input m → R
  | .inl (false,i) => x i
  | .inl (true,i) => y i
  | .inr j => z j

def falsify {R : Type} [CommRing R] (x y : Fin m → R) : Slot m → R
  | .inl false => ∏ i, x i
  | .inl true => ∏ j, y j
  | .inr (i,j) => (1+x i)*(1+y j)

def Short (m : ℕ) : Prop :=
  (certificate m).gates ≤ 2*m*m + 3*m + 4 ∧
  ((certificate m).eval (MvPolynomial.X : Input m → MvPolynomial (Input m) (ZMod 2))).totalDegree
    ≤ 2*m-1 ∧
  ∀ (R : Type) [CommRing R] [CharP R 2] (x y : Fin m → R),
    (certificate m).eval (assignment x y (fun _ => 0)) = 0 ∧
    (certificate m).eval (assignment x y (falsify x y)) = 1
end Expr

structure RootedBrambleData
    (I V N : Type*) [Fintype I] [Fintype V] [DecidableEq V] where
  ancestor : N → N → Prop
  depth : N → Nat
  branches : I → Finset V
  bags : N → Finset V
  root : I → N
  ancestor_refl : ∀ n, ancestor n n
  ancestor_trans : ∀ {a b c}, ancestor a b → ancestor b c → ancestor a c
  ancestor_antisymm : ∀ {a b}, ancestor a b → ancestor b a → a = b
  ancestors_comparable : ∀ {a b c}, ancestor a c → ancestor b c →
    ancestor a b ∨ ancestor b a
  depth_mono : ∀ {a b}, ancestor a b → depth a ≤ depth b
  depth_strict : ∀ {a b}, ancestor a b → a ≠ b → depth a < depth b
  occurs_root : ∀ i, ∃ v, v ∈ branches i ∧ v ∈ bags (root i)
  root_below_occurrence : ∀ i n, (∃ v, v ∈ branches i ∧ v ∈ bags n) →
    ancestor (root i) n
  interval : ∀ i n₁ n₂,
    (∃ v, v ∈ branches i ∧ v ∈ bags n₂) →
    ancestor (root i) n₁ → ancestor n₁ n₂ →
    ∃ v, v ∈ branches i ∧ v ∈ bags n₁
  pairwise_touch : ∀ i j, ∃ n,
    (∃ v, v ∈ branches i ∧ v ∈ bags n) ∧
    (∃ v, v ∈ branches j ∧ v ∈ bags n)
  disjoint_branches : ∀ {i j}, i ≠ j → Disjoint (branches i) (branches j)

abbrev IncidenceVertex (m : Nat) := Sum (Fin m) (Sum (Fin m) (Fin m × Fin m))

namespace IncidenceVertex

def x {m : Nat} (i : Fin m) : IncidenceVertex m := Sum.inl i

def y {m : Nat} (j : Fin m) : IncidenceVertex m := Sum.inr (Sum.inl j)

def cross {m : Nat} (i j : Fin m) : IncidenceVertex m :=
  Sum.inr (Sum.inr (i, j))

end IncidenceVertex

def IncidenceAdj {m : Nat} (u v : IncidenceVertex m) : Prop :=
  match u, v with
  | .inl i, .inr (.inr (j, _)) => i = j
  | .inr (.inr (i, _)), .inl j => i = j
  | .inr (.inl j), .inr (.inr (_, k)) => j = k
  | .inr (.inr (_, i)), .inr (.inl j) => i = j
  | _, _ => False

abbrev PairBranchIndex (m : Nat) := Sum (Fin (m - 1)) Bool

def pairBranchFin {m : Nat} (hm : 2 ≤ m) (i : Fin (m - 1)) : Fin m :=
  Fin.castLE (Nat.sub_le m 1) i

def lastBranchFin (m : Nat) (hm : 2 ≤ m) : Fin m :=
  ⟨m - 1, Nat.sub_lt
    (Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0 < 2) hm))
    (by decide : 0 < 1)⟩

def incidenceRow {m : Nat} (i : Fin m) : Finset (IncidenceVertex m) :=
  Finset.univ.image (fun j : Fin m => IncidenceVertex.cross i j)

def IncidenceBranch {m : Nat} (hm : 2 ≤ m) (k : PairBranchIndex m) :
    Finset (IncidenceVertex m) :=
  match k with
  | .inl i =>
      let a := pairBranchFin hm i
      {IncidenceVertex.x a, IncidenceVertex.y a} ∪ incidenceRow a
  | .inr false =>
      let a := lastBranchFin m hm
      {IncidenceVertex.x a} ∪ incidenceRow a
  | .inr true =>
      {IncidenceVertex.y (lastBranchFin m hm)}

def IncidenceConnected (m : Nat) (S : Finset (IncidenceVertex m)) : Prop :=
  ∃ center ∈ S, ∀ v ∈ S,
    v = center ∨ IncidenceAdj center v ∨
      ∃ w ∈ S, IncidenceAdj center w ∧ IncidenceAdj w v

/-- Rooted running-intersection presentation on the cross-clause subgraph.
    The top of a vertex's nonempty occurrence subtree is recorded explicitly. -/
structure Decomposition (m : ℕ) (N : Type) where
  bags : N → Finset (IncidenceVertex m)
  anc : N → N → Prop
  lvl : N → ℕ
  refl : ∀ a, anc a a
  trans : ∀ {a b c}, anc a b → anc b c → anc a c
  antisymm : ∀ {a b}, anc a b → anc b a → a=b
  compare : ∀ {a b c}, anc a c → anc b c → anc a b ∨ anc b a
  mono : ∀ {a b}, anc a b → lvl a ≤ lvl b
  strict : ∀ {a b}, anc a b → a ≠ b → lvl a < lvl b
  top : IncidenceVertex m → N
  vertex : ∀ u, u ∈ bags (top u)
  above : ∀ {u n}, u ∈ bags n → anc (top u) n
  connected : ∀ {u n a}, u ∈ bags n → anc (top u) a → anc a n → u ∈ bags a
  edge : ∀ {u v}, IncidenceAdj u v → ∃ n, u ∈ bags n ∧ v ∈ bags n

def Minimal (m : ℕ) : Prop :=
  (¬ ∃ a : Assignment m, Satisfies a) ∧
  (∀ i j : Fin m, ∃ a : Assignment m, LeftClause a ∧ RightClause a ∧
    (∀ u v, (u, v) ≠ (i, j) → CrossClause a u v) ∧ ¬ CrossClause a i j) ∧
  (∃ a : Assignment m, (∀ i j, CrossClause a i j) ∧ RightClause a ∧ ¬ LeftClause a) ∧
  (∃ a : Assignment m, (∀ i j, CrossClause a i j) ∧ LeftClause a ∧ ¬ RightClause a)

def Wide (m : ℕ) : Prop := ∀ (N : Type) (D : Decomposition m N), ∃ n, m+1 ≤ (D.bags n).card

end P06WidePair


