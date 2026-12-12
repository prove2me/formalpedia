-- Prove2me | Definitions.hex_e7.hex_93.Def_P06ThresholdEight
-- name    : P06ThresholdEight
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T04:31:21.305583+00:00
-- url     : https://prove2.me/theorems/e793ed0f-c46f-50cb-b0e9-190dbe976d8c
-- title:
--   Ordinary IPS certificates for two explicit eight-position threshold encodings over $\mathbb F_2$
-- statement:
--   A clause is stored as a list of factors of its falsification polynomial. The pairs $(j,\mathrm{false})$ and $(j,\mathrm{true})$ mean $X_j$ and $1+X_j$, respectively. The two tables specify all 142 original and 416 re-encoded products. The first eight coordinates are $x$, the next eight are $u$, and the remaining 70 in the second table are auxiliary variables.
--
--   A source polynomial is a sum of monomials in variables, clause placeholders and Boolean placeholders. Repetitions in a monomial count with multiplicity. The evaluation interface ranges over all commutative unital rings with $a+a=0$, so that identities are formal, not just Boolean tests. `HasRef` asks for a refutation with a given degree bound; `ExactMin` also quantifies over all lower degree bounds.
-- source:
--   Fixed eight-position threshold IPS verification, 11 December 2026, “Results already kernel checked”, original and re-encoded bounds. Exact signed tables in P06ThresholdEight: FixedOriginalLower.clauses and FixedNumericLower.clauses. Frozen data SHA-256: 80e5d256aa36623662bfc2bf3613e9c47313afafec487a1d417b1a68eeb602b4.

import Std

/- Two fixed registries of signed clause-violation products. Each (i,false)
   represents the factor X_i and (i,true) represents 1+X_i. All input and
   auxiliary variables have separate Boolean-generator slots. -/
namespace P06.Gates
structure F2Ops (R : Type) where
  z : R
  u : R
  a : R → R → R
  m : R → R → R
  az : ∀ x, a z x = x
  aa : ∀ x y t, a (a x y) t = a x (a y t)
  ac : ∀ x y, a x y = a y x
  self : ∀ x, a x x = z
  mu : ∀ x, m u x = x
  mz : ∀ x, m z x = z
  ma : ∀ x y t, m (m x y) t = m x (m y t)
  mc : ∀ x y, m x y = m y x
  dist : ∀ x y t, m x (a y t) = a (m x y) (m x t)
end P06.Gates

namespace P06.Template
variable {α R : Type}
abbrev Source (α : Type) := List (List α)
def evMono (one : R) (mul : R → R → R) (e : α → R) (m : List α) : R :=
  (m.map e).foldr mul one
def evSource (zero one : R) (add mul : R → R → R) (e : α → R) (p : Source α) : R :=
  (p.map (evMono one mul e)).foldr add zero
end P06.Template

namespace P06.Tail
open P06.Gates P06.Template
variable {q m : Nat} {R : Type}
inductive RegistryId (q m : Nat) where
  | var (i : Fin q)
  | bool (i : Fin q)
  | slot (j : Fin m)

abbrev Rows (q m : Nat) := Fin m → List (Fin q × Bool)
def f2Lit (o : F2Ops R) (e : Fin q → R) (a : Fin q × Bool) : R :=
  if a.2 then o.a o.u (e a.1) else e a.1

def strongOrd (o : F2Ops R) (clauses : Fin m → List (Fin q × Bool)) (e : Fin q → R)
    (sid : RegistryId q m) : R :=
  match sid with
  | .var i => e i
  | .bool i => o.m (e i) (o.a o.u (e i))
  | .slot j => ((clauses j).map (f2Lit o e)).foldr o.m o.u

def weakOrd (o : F2Ops R) (e : Fin q → R) (sid : RegistryId q m) : R :=
  match sid with
  | .var i => e i
  | _ => o.z

def certEval (o : F2Ops R) (g : RegistryId q m → R) (p : List (List (RegistryId q m))) : R :=
  evSource o.z o.u o.a o.m g p

/-- Formal identities: the same list of source monomials must work under
    every interpretation in every commutative ring of characteristic two. -/
def HasRef (cl : Rows q m) (d : Nat) : Prop :=
  ∃ p : List (List (RegistryId q m)), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Fin q → R), certEval o (strongOrd o cl e) p = o.u) ∧
    (∀ (R : Type) (o : F2Ops R) (e : Fin q → R), certEval o (weakOrd o e) p = o.z)

def ExactMin (cl : Rows q m) (k : Nat) : Prop :=
  HasRef cl k ∧ ∀ d, HasRef cl d → k ≤ d

namespace FixedOriginalLower
def clauses (j : Fin 142) : List (Fin 16 × Bool) :=
  (if j.val < 71 then (if j.val < 35 then (if j.val < 17 then (if j.val < 8 then (if j.val < 4 then (if j.val < 2 then (if j.val < 1 then [(0,false),(1,false),(2,false),(3,false)] else [(0,false),(1,false),(2,false),(4,false)]) else
  (if j.val < 3 then [(0,false),(1,false),(2,false),(5,false)] else [(0,false),(1,false),(2,false),(6,false)])) else
  (if j.val < 6 then (if j.val < 5 then [(0,false),(1,false),(2,false),(7,false)] else [(0,false),(1,false),(3,false),(4,false)]) else
  (if j.val < 7 then [(0,false),(1,false),(3,false),(5,false)] else [(0,false),(1,false),(3,false),(6,false)]))) else
  (if j.val < 12 then (if j.val < 10 then (if j.val < 9 then [(0,false),(1,false),(3,false),(7,false)] else [(0,false),(1,false),(4,false),(5,false)]) else
  (if j.val < 11 then [(0,false),(1,false),(4,false),(6,false)] else [(0,false),(1,false),(4,false),(7,false)])) else
  (if j.val < 14 then (if j.val < 13 then [(0,false),(1,false),(5,false),(6,false)] else [(0,false),(1,false),(5,false),(7,false)]) else
  (if j.val < 15 then [(0,false),(1,false),(6,false),(7,false)] else
  (if j.val < 16 then [(0,false),(2,false),(3,false),(4,false)] else [(0,false),(2,false),(3,false),(5,false)]))))) else
  (if j.val < 26 then (if j.val < 21 then (if j.val < 19 then (if j.val < 18 then [(0,false),(2,false),(3,false),(6,false)] else [(0,false),(2,false),(3,false),(7,false)]) else
  (if j.val < 20 then [(0,false),(2,false),(4,false),(5,false)] else [(0,false),(2,false),(4,false),(6,false)])) else
  (if j.val < 23 then (if j.val < 22 then [(0,false),(2,false),(4,false),(7,false)] else [(0,false),(2,false),(5,false),(6,false)]) else
  (if j.val < 24 then [(0,false),(2,false),(5,false),(7,false)] else
  (if j.val < 25 then [(0,false),(2,false),(6,false),(7,false)] else [(0,false),(3,false),(4,false),(5,false)])))) else
  (if j.val < 30 then (if j.val < 28 then (if j.val < 27 then [(0,false),(3,false),(4,false),(6,false)] else [(0,false),(3,false),(4,false),(7,false)]) else
  (if j.val < 29 then [(0,false),(3,false),(5,false),(6,false)] else [(0,false),(3,false),(5,false),(7,false)])) else
  (if j.val < 32 then (if j.val < 31 then [(0,false),(3,false),(6,false),(7,false)] else [(0,false),(4,false),(5,false),(6,false)]) else
  (if j.val < 33 then [(0,false),(4,false),(5,false),(7,false)] else
  (if j.val < 34 then [(0,false),(4,false),(6,false),(7,false)] else [(0,false),(5,false),(6,false),(7,false)])))))) else
  (if j.val < 53 then (if j.val < 44 then (if j.val < 39 then (if j.val < 37 then (if j.val < 36 then [(1,false),(2,false),(3,false),(4,false)] else [(1,false),(2,false),(3,false),(5,false)]) else
  (if j.val < 38 then [(1,false),(2,false),(3,false),(6,false)] else [(1,false),(2,false),(3,false),(7,false)])) else
  (if j.val < 41 then (if j.val < 40 then [(1,false),(2,false),(4,false),(5,false)] else [(1,false),(2,false),(4,false),(6,false)]) else
  (if j.val < 42 then [(1,false),(2,false),(4,false),(7,false)] else
  (if j.val < 43 then [(1,false),(2,false),(5,false),(6,false)] else [(1,false),(2,false),(5,false),(7,false)])))) else
  (if j.val < 48 then (if j.val < 46 then (if j.val < 45 then [(1,false),(2,false),(6,false),(7,false)] else [(1,false),(3,false),(4,false),(5,false)]) else
  (if j.val < 47 then [(1,false),(3,false),(4,false),(6,false)] else [(1,false),(3,false),(4,false),(7,false)])) else
  (if j.val < 50 then (if j.val < 49 then [(1,false),(3,false),(5,false),(6,false)] else [(1,false),(3,false),(5,false),(7,false)]) else
  (if j.val < 51 then [(1,false),(3,false),(6,false),(7,false)] else
  (if j.val < 52 then [(1,false),(4,false),(5,false),(6,false)] else [(1,false),(4,false),(5,false),(7,false)]))))) else
  (if j.val < 62 then (if j.val < 57 then (if j.val < 55 then (if j.val < 54 then [(1,false),(4,false),(6,false),(7,false)] else [(1,false),(5,false),(6,false),(7,false)]) else
  (if j.val < 56 then [(2,false),(3,false),(4,false),(5,false)] else [(2,false),(3,false),(4,false),(6,false)])) else
  (if j.val < 59 then (if j.val < 58 then [(2,false),(3,false),(4,false),(7,false)] else [(2,false),(3,false),(5,false),(6,false)]) else
  (if j.val < 60 then [(2,false),(3,false),(5,false),(7,false)] else
  (if j.val < 61 then [(2,false),(3,false),(6,false),(7,false)] else [(2,false),(4,false),(5,false),(6,false)])))) else
  (if j.val < 66 then (if j.val < 64 then (if j.val < 63 then [(2,false),(4,false),(5,false),(7,false)] else [(2,false),(4,false),(6,false),(7,false)]) else
  (if j.val < 65 then [(2,false),(5,false),(6,false),(7,false)] else [(3,false),(4,false),(5,false),(6,false)])) else
  (if j.val < 68 then (if j.val < 67 then [(3,false),(4,false),(5,false),(7,false)] else [(3,false),(4,false),(6,false),(7,false)]) else
  (if j.val < 69 then [(3,false),(5,false),(6,false),(7,false)] else
  (if j.val < 70 then [(4,false),(5,false),(6,false),(7,false)] else [(8,false),(9,false),(10,false),(11,false),(12,false)]))))))) else
  (if j.val < 106 then (if j.val < 88 then (if j.val < 79 then (if j.val < 75 then (if j.val < 73 then (if j.val < 72 then [(8,false),(9,false),(10,false),(11,false),(13,false)] else [(8,false),(9,false),(10,false),(11,false),(14,false)]) else
  (if j.val < 74 then [(8,false),(9,false),(10,false),(11,false),(15,false)] else [(8,false),(9,false),(10,false),(12,false),(13,false)])) else
  (if j.val < 77 then (if j.val < 76 then [(8,false),(9,false),(10,false),(12,false),(14,false)] else [(8,false),(9,false),(10,false),(12,false),(15,false)]) else
  (if j.val < 78 then [(8,false),(9,false),(10,false),(13,false),(14,false)] else [(8,false),(9,false),(10,false),(13,false),(15,false)]))) else
  (if j.val < 83 then (if j.val < 81 then (if j.val < 80 then [(8,false),(9,false),(10,false),(14,false),(15,false)] else [(8,false),(9,false),(11,false),(12,false),(13,false)]) else
  (if j.val < 82 then [(8,false),(9,false),(11,false),(12,false),(14,false)] else [(8,false),(9,false),(11,false),(12,false),(15,false)])) else
  (if j.val < 85 then (if j.val < 84 then [(8,false),(9,false),(11,false),(13,false),(14,false)] else [(8,false),(9,false),(11,false),(13,false),(15,false)]) else
  (if j.val < 86 then [(8,false),(9,false),(11,false),(14,false),(15,false)] else
  (if j.val < 87 then [(8,false),(9,false),(12,false),(13,false),(14,false)] else [(8,false),(9,false),(12,false),(13,false),(15,false)]))))) else
  (if j.val < 97 then (if j.val < 92 then (if j.val < 90 then (if j.val < 89 then [(8,false),(9,false),(12,false),(14,false),(15,false)] else [(8,false),(9,false),(13,false),(14,false),(15,false)]) else
  (if j.val < 91 then [(8,false),(10,false),(11,false),(12,false),(13,false)] else [(8,false),(10,false),(11,false),(12,false),(14,false)])) else
  (if j.val < 94 then (if j.val < 93 then [(8,false),(10,false),(11,false),(12,false),(15,false)] else [(8,false),(10,false),(11,false),(13,false),(14,false)]) else
  (if j.val < 95 then [(8,false),(10,false),(11,false),(13,false),(15,false)] else
  (if j.val < 96 then [(8,false),(10,false),(11,false),(14,false),(15,false)] else [(8,false),(10,false),(12,false),(13,false),(14,false)])))) else
  (if j.val < 101 then (if j.val < 99 then (if j.val < 98 then [(8,false),(10,false),(12,false),(13,false),(15,false)] else [(8,false),(10,false),(12,false),(14,false),(15,false)]) else
  (if j.val < 100 then [(8,false),(10,false),(13,false),(14,false),(15,false)] else [(8,false),(11,false),(12,false),(13,false),(14,false)])) else
  (if j.val < 103 then (if j.val < 102 then [(8,false),(11,false),(12,false),(13,false),(15,false)] else [(8,false),(11,false),(12,false),(14,false),(15,false)]) else
  (if j.val < 104 then [(8,false),(11,false),(13,false),(14,false),(15,false)] else
  (if j.val < 105 then [(8,false),(12,false),(13,false),(14,false),(15,false)] else [(9,false),(10,false),(11,false),(12,false),(13,false)])))))) else
  (if j.val < 124 then (if j.val < 115 then (if j.val < 110 then (if j.val < 108 then (if j.val < 107 then [(9,false),(10,false),(11,false),(12,false),(14,false)] else [(9,false),(10,false),(11,false),(12,false),(15,false)]) else
  (if j.val < 109 then [(9,false),(10,false),(11,false),(13,false),(14,false)] else [(9,false),(10,false),(11,false),(13,false),(15,false)])) else
  (if j.val < 112 then (if j.val < 111 then [(9,false),(10,false),(11,false),(14,false),(15,false)] else [(9,false),(10,false),(12,false),(13,false),(14,false)]) else
  (if j.val < 113 then [(9,false),(10,false),(12,false),(13,false),(15,false)] else
  (if j.val < 114 then [(9,false),(10,false),(12,false),(14,false),(15,false)] else [(9,false),(10,false),(13,false),(14,false),(15,false)])))) else
  (if j.val < 119 then (if j.val < 117 then (if j.val < 116 then [(9,false),(11,false),(12,false),(13,false),(14,false)] else [(9,false),(11,false),(12,false),(13,false),(15,false)]) else
  (if j.val < 118 then [(9,false),(11,false),(12,false),(14,false),(15,false)] else [(9,false),(11,false),(13,false),(14,false),(15,false)])) else
  (if j.val < 121 then (if j.val < 120 then [(9,false),(12,false),(13,false),(14,false),(15,false)] else [(10,false),(11,false),(12,false),(13,false),(14,false)]) else
  (if j.val < 122 then [(10,false),(11,false),(12,false),(13,false),(15,false)] else
  (if j.val < 123 then [(10,false),(11,false),(12,false),(14,false),(15,false)] else [(10,false),(11,false),(13,false),(14,false),(15,false)]))))) else
  (if j.val < 133 then (if j.val < 128 then (if j.val < 126 then (if j.val < 125 then [(10,false),(12,false),(13,false),(14,false),(15,false)] else [(11,false),(12,false),(13,false),(14,false),(15,false)]) else
  (if j.val < 127 then [(0,false),(8,false)] else [(0,true),(8,true)])) else
  (if j.val < 130 then (if j.val < 129 then [(1,false),(9,false)] else [(1,true),(9,true)]) else
  (if j.val < 131 then [(2,false),(10,false)] else
  (if j.val < 132 then [(2,true),(10,true)] else [(3,false),(11,false)])))) else
  (if j.val < 137 then (if j.val < 135 then (if j.val < 134 then [(3,true),(11,true)] else [(4,false),(12,false)]) else
  (if j.val < 136 then [(4,true),(12,true)] else [(5,false),(13,false)])) else
  (if j.val < 139 then (if j.val < 138 then [(5,true),(13,true)] else [(6,false),(14,false)]) else
  (if j.val < 140 then [(6,true),(14,true)] else
  (if j.val < 141 then [(7,false),(15,false)] else [(7,true),(15,true)]))))))))
end FixedOriginalLower

namespace FixedNumericLower
def clauses (j : Fin 416) : List (Fin 86 × Bool) :=
  (if j.val < 208 then (if j.val < 104 then (if j.val < 52 then (if j.val < 26 then (if j.val < 13 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then [(16,false),(0,true)] else
  (if j.val < 2 then [(16,false),(0,false),(1,true)] else [(16,true),(0,false),(1,false)])) else
  (if j.val < 4 then [(17,false),(2,true)] else
  (if j.val < 5 then [(17,false),(2,false),(3,true)] else [(17,true),(2,false),(3,false)]))) else
  (if j.val < 9 then (if j.val < 7 then [(16,false),(17,false)] else
  (if j.val < 8 then [(18,false),(2,true)] else [(18,false),(2,false),(4,true)])) else
  (if j.val < 11 then (if j.val < 10 then [(18,true),(2,false),(4,false)] else [(16,false),(18,false)]) else
  (if j.val < 12 then [(19,false),(2,true)] else [(19,false),(2,false),(5,true)])))) else
  (if j.val < 19 then (if j.val < 16 then (if j.val < 14 then [(19,true),(2,false),(5,false)] else
  (if j.val < 15 then [(16,false),(19,false)] else [(20,false),(2,true)])) else
  (if j.val < 17 then [(20,false),(2,false),(6,true)] else
  (if j.val < 18 then [(20,true),(2,false),(6,false)] else [(16,false),(20,false)]))) else
  (if j.val < 22 then (if j.val < 20 then [(21,false),(2,true)] else
  (if j.val < 21 then [(21,false),(2,false),(7,true)] else [(21,true),(2,false),(7,false)])) else
  (if j.val < 24 then (if j.val < 23 then [(16,false),(21,false)] else [(22,false),(3,true)]) else
  (if j.val < 25 then [(22,false),(3,false),(4,true)] else [(22,true),(3,false),(4,false)]))))) else
  (if j.val < 39 then (if j.val < 32 then (if j.val < 29 then (if j.val < 27 then [(16,false),(22,false)] else
  (if j.val < 28 then [(23,false),(3,true)] else [(23,false),(3,false),(5,true)])) else
  (if j.val < 30 then [(23,true),(3,false),(5,false)] else
  (if j.val < 31 then [(16,false),(23,false)] else [(24,false),(3,true)]))) else
  (if j.val < 35 then (if j.val < 33 then [(24,false),(3,false),(6,true)] else
  (if j.val < 34 then [(24,true),(3,false),(6,false)] else [(16,false),(24,false)])) else
  (if j.val < 37 then (if j.val < 36 then [(25,false),(3,true)] else [(25,false),(3,false),(7,true)]) else
  (if j.val < 38 then [(25,true),(3,false),(7,false)] else [(16,false),(25,false)])))) else
  (if j.val < 45 then (if j.val < 42 then (if j.val < 40 then [(26,false),(4,true)] else
  (if j.val < 41 then [(26,false),(4,false),(5,true)] else [(26,true),(4,false),(5,false)])) else
  (if j.val < 43 then [(16,false),(26,false)] else
  (if j.val < 44 then [(27,false),(4,true)] else [(27,false),(4,false),(6,true)]))) else
  (if j.val < 48 then (if j.val < 46 then [(27,true),(4,false),(6,false)] else
  (if j.val < 47 then [(16,false),(27,false)] else [(28,false),(4,true)])) else
  (if j.val < 50 then (if j.val < 49 then [(28,false),(4,false),(7,true)] else [(28,true),(4,false),(7,false)]) else
  (if j.val < 51 then [(16,false),(28,false)] else [(29,false),(5,true)])))))) else
  (if j.val < 78 then (if j.val < 65 then (if j.val < 58 then (if j.val < 55 then (if j.val < 53 then [(29,false),(5,false),(6,true)] else
  (if j.val < 54 then [(29,true),(5,false),(6,false)] else [(16,false),(29,false)])) else
  (if j.val < 56 then [(30,false),(5,true)] else
  (if j.val < 57 then [(30,false),(5,false),(7,true)] else [(30,true),(5,false),(7,false)]))) else
  (if j.val < 61 then (if j.val < 59 then [(16,false),(30,false)] else
  (if j.val < 60 then [(31,false),(6,true)] else [(31,false),(6,false),(7,true)])) else
  (if j.val < 63 then (if j.val < 62 then [(31,true),(6,false),(7,false)] else [(16,false),(31,false)]) else
  (if j.val < 64 then [(32,false),(0,true)] else [(32,false),(0,false),(2,true)])))) else
  (if j.val < 71 then (if j.val < 68 then (if j.val < 66 then [(32,true),(0,false),(2,false)] else
  (if j.val < 67 then [(32,false),(22,false)] else [(32,false),(23,false)])) else
  (if j.val < 69 then [(32,false),(24,false)] else
  (if j.val < 70 then [(32,false),(25,false)] else [(32,false),(26,false)]))) else
  (if j.val < 74 then (if j.val < 72 then [(32,false),(27,false)] else
  (if j.val < 73 then [(32,false),(28,false)] else [(32,false),(29,false)])) else
  (if j.val < 76 then (if j.val < 75 then [(32,false),(30,false)] else [(32,false),(31,false)]) else
  (if j.val < 77 then [(33,false),(0,true)] else [(33,false),(0,false),(3,true)]))))) else
  (if j.val < 91 then (if j.val < 84 then (if j.val < 81 then (if j.val < 79 then [(33,true),(0,false),(3,false)] else
  (if j.val < 80 then [(33,false),(26,false)] else [(33,false),(27,false)])) else
  (if j.val < 82 then [(33,false),(28,false)] else
  (if j.val < 83 then [(33,false),(29,false)] else [(33,false),(30,false)]))) else
  (if j.val < 87 then (if j.val < 85 then [(33,false),(31,false)] else
  (if j.val < 86 then [(34,false),(0,true)] else [(34,false),(0,false),(4,true)])) else
  (if j.val < 89 then (if j.val < 88 then [(34,true),(0,false),(4,false)] else [(34,false),(29,false)]) else
  (if j.val < 90 then [(34,false),(30,false)] else [(34,false),(31,false)])))) else
  (if j.val < 97 then (if j.val < 94 then (if j.val < 92 then [(35,false),(0,true)] else
  (if j.val < 93 then [(35,false),(0,false),(5,true)] else [(35,true),(0,false),(5,false)])) else
  (if j.val < 95 then [(35,false),(31,false)] else
  (if j.val < 96 then [(36,false),(1,true)] else [(36,false),(1,false),(2,true)]))) else
  (if j.val < 100 then (if j.val < 98 then [(36,true),(1,false),(2,false)] else
  (if j.val < 99 then [(36,false),(22,false)] else [(36,false),(23,false)])) else
  (if j.val < 102 then (if j.val < 101 then [(36,false),(24,false)] else [(36,false),(25,false)]) else
  (if j.val < 103 then [(36,false),(26,false)] else [(36,false),(27,false)]))))))) else
  (if j.val < 156 then (if j.val < 130 then (if j.val < 117 then (if j.val < 110 then (if j.val < 107 then (if j.val < 105 then [(36,false),(28,false)] else
  (if j.val < 106 then [(36,false),(29,false)] else [(36,false),(30,false)])) else
  (if j.val < 108 then [(36,false),(31,false)] else
  (if j.val < 109 then [(37,false),(1,true)] else [(37,false),(1,false),(3,true)]))) else
  (if j.val < 113 then (if j.val < 111 then [(37,true),(1,false),(3,false)] else
  (if j.val < 112 then [(37,false),(26,false)] else [(37,false),(27,false)])) else
  (if j.val < 115 then (if j.val < 114 then [(37,false),(28,false)] else [(37,false),(29,false)]) else
  (if j.val < 116 then [(37,false),(30,false)] else [(37,false),(31,false)])))) else
  (if j.val < 123 then (if j.val < 120 then (if j.val < 118 then [(38,false),(1,true)] else
  (if j.val < 119 then [(38,false),(1,false),(4,true)] else [(38,true),(1,false),(4,false)])) else
  (if j.val < 121 then [(38,false),(29,false)] else
  (if j.val < 122 then [(38,false),(30,false)] else [(38,false),(31,false)]))) else
  (if j.val < 126 then (if j.val < 124 then [(39,false),(1,true)] else
  (if j.val < 125 then [(39,false),(1,false),(5,true)] else [(39,true),(1,false),(5,false)])) else
  (if j.val < 128 then (if j.val < 127 then [(39,false),(31,false)] else [(17,false),(26,false)]) else
  (if j.val < 129 then [(17,false),(27,false)] else [(17,false),(28,false)]))))) else
  (if j.val < 143 then (if j.val < 136 then (if j.val < 133 then (if j.val < 131 then [(17,false),(29,false)] else
  (if j.val < 132 then [(17,false),(30,false)] else [(17,false),(31,false)])) else
  (if j.val < 134 then [(18,false),(29,false)] else
  (if j.val < 135 then [(18,false),(30,false)] else [(18,false),(31,false)]))) else
  (if j.val < 139 then (if j.val < 137 then [(19,false),(31,false)] else
  (if j.val < 138 then [(22,false),(29,false)] else [(22,false),(30,false)])) else
  (if j.val < 141 then (if j.val < 140 then [(22,false),(31,false)] else [(23,false),(31,false)]) else
  (if j.val < 142 then [(26,false),(31,false)] else [(40,false),(8,true)])))) else
  (if j.val < 149 then (if j.val < 146 then (if j.val < 144 then [(40,false),(8,false),(9,true)] else
  (if j.val < 145 then [(40,true),(8,false),(9,false)] else [(41,false),(10,true)])) else
  (if j.val < 147 then [(41,false),(10,false),(11,true)] else
  (if j.val < 148 then [(41,true),(10,false),(11,false)] else [(40,false),(41,false),(12,false)]))) else
  (if j.val < 152 then (if j.val < 150 then [(40,false),(41,false),(13,false)] else
  (if j.val < 151 then [(40,false),(41,false),(14,false)] else [(40,false),(41,false),(15,false)])) else
  (if j.val < 154 then (if j.val < 153 then [(42,false),(10,true)] else [(42,false),(10,false),(12,true)]) else
  (if j.val < 155 then [(42,true),(10,false),(12,false)] else [(40,false),(42,false),(13,false)])))))) else
  (if j.val < 182 then (if j.val < 169 then (if j.val < 162 then (if j.val < 159 then (if j.val < 157 then [(40,false),(42,false),(14,false)] else
  (if j.val < 158 then [(40,false),(42,false),(15,false)] else [(43,false),(10,true)])) else
  (if j.val < 160 then [(43,false),(10,false),(13,true)] else
  (if j.val < 161 then [(43,true),(10,false),(13,false)] else [(40,false),(43,false),(14,false)]))) else
  (if j.val < 165 then (if j.val < 163 then [(40,false),(43,false),(15,false)] else
  (if j.val < 164 then [(44,false),(10,true)] else [(44,false),(10,false),(14,true)])) else
  (if j.val < 167 then (if j.val < 166 then [(44,true),(10,false),(14,false)] else [(40,false),(44,false),(15,false)]) else
  (if j.val < 168 then [(45,false),(11,true)] else [(45,false),(11,false),(12,true)])))) else
  (if j.val < 175 then (if j.val < 172 then (if j.val < 170 then [(45,true),(11,false),(12,false)] else
  (if j.val < 171 then [(40,false),(45,false),(13,false)] else [(40,false),(45,false),(14,false)])) else
  (if j.val < 173 then [(40,false),(45,false),(15,false)] else
  (if j.val < 174 then [(46,false),(11,true)] else [(46,false),(11,false),(13,true)]))) else
  (if j.val < 178 then (if j.val < 176 then [(46,true),(11,false),(13,false)] else
  (if j.val < 177 then [(40,false),(46,false),(14,false)] else [(40,false),(46,false),(15,false)])) else
  (if j.val < 180 then (if j.val < 179 then [(47,false),(11,true)] else [(47,false),(11,false),(14,true)]) else
  (if j.val < 181 then [(47,true),(11,false),(14,false)] else [(40,false),(47,false),(15,false)]))))) else
  (if j.val < 195 then (if j.val < 188 then (if j.val < 185 then (if j.val < 183 then [(48,false),(12,true)] else
  (if j.val < 184 then [(48,false),(12,false),(13,true)] else [(48,true),(12,false),(13,false)])) else
  (if j.val < 186 then [(40,false),(48,false),(14,false)] else
  (if j.val < 187 then [(40,false),(48,false),(15,false)] else [(49,false),(12,true)]))) else
  (if j.val < 191 then (if j.val < 189 then [(49,false),(12,false),(14,true)] else
  (if j.val < 190 then [(49,true),(12,false),(14,false)] else [(40,false),(49,false),(15,false)])) else
  (if j.val < 193 then (if j.val < 192 then [(50,false),(13,true)] else [(50,false),(13,false),(14,true)]) else
  (if j.val < 194 then [(50,true),(13,false),(14,false)] else [(40,false),(50,false),(15,false)])))) else
  (if j.val < 201 then (if j.val < 198 then (if j.val < 196 then [(51,false),(8,true)] else
  (if j.val < 197 then [(51,false),(8,false),(10,true)] else [(51,true),(8,false),(10,false)])) else
  (if j.val < 199 then [(51,false),(45,false),(13,false)] else
  (if j.val < 200 then [(51,false),(45,false),(14,false)] else [(51,false),(45,false),(15,false)]))) else
  (if j.val < 204 then (if j.val < 202 then [(51,false),(46,false),(14,false)] else
  (if j.val < 203 then [(51,false),(46,false),(15,false)] else [(51,false),(47,false),(15,false)])) else
  (if j.val < 206 then (if j.val < 205 then [(51,false),(48,false),(14,false)] else [(51,false),(48,false),(15,false)]) else
  (if j.val < 207 then [(51,false),(49,false),(15,false)] else [(51,false),(50,false),(15,false)])))))))) else
  (if j.val < 312 then (if j.val < 260 then (if j.val < 234 then (if j.val < 221 then (if j.val < 214 then (if j.val < 211 then (if j.val < 209 then [(52,false),(8,true)] else
  (if j.val < 210 then [(52,false),(8,false),(11,true)] else [(52,true),(8,false),(11,false)])) else
  (if j.val < 212 then [(52,false),(48,false),(14,false)] else
  (if j.val < 213 then [(52,false),(48,false),(15,false)] else [(52,false),(49,false),(15,false)]))) else
  (if j.val < 217 then (if j.val < 215 then [(52,false),(50,false),(15,false)] else
  (if j.val < 216 then [(53,false),(8,true)] else [(53,false),(8,false),(12,true)])) else
  (if j.val < 219 then (if j.val < 218 then [(53,true),(8,false),(12,false)] else [(53,false),(50,false),(15,false)]) else
  (if j.val < 220 then [(54,false),(9,true)] else [(54,false),(9,false),(10,true)])))) else
  (if j.val < 227 then (if j.val < 224 then (if j.val < 222 then [(54,true),(9,false),(10,false)] else
  (if j.val < 223 then [(54,false),(45,false),(13,false)] else [(54,false),(45,false),(14,false)])) else
  (if j.val < 225 then [(54,false),(45,false),(15,false)] else
  (if j.val < 226 then [(54,false),(46,false),(14,false)] else [(54,false),(46,false),(15,false)]))) else
  (if j.val < 230 then (if j.val < 228 then [(54,false),(47,false),(15,false)] else
  (if j.val < 229 then [(54,false),(48,false),(14,false)] else [(54,false),(48,false),(15,false)])) else
  (if j.val < 232 then (if j.val < 231 then [(54,false),(49,false),(15,false)] else [(54,false),(50,false),(15,false)]) else
  (if j.val < 233 then [(55,false),(9,true)] else [(55,false),(9,false),(11,true)]))))) else
  (if j.val < 247 then (if j.val < 240 then (if j.val < 237 then (if j.val < 235 then [(55,true),(9,false),(11,false)] else
  (if j.val < 236 then [(55,false),(48,false),(14,false)] else [(55,false),(48,false),(15,false)])) else
  (if j.val < 238 then [(55,false),(49,false),(15,false)] else
  (if j.val < 239 then [(55,false),(50,false),(15,false)] else [(56,false),(9,true)]))) else
  (if j.val < 243 then (if j.val < 241 then [(56,false),(9,false),(12,true)] else
  (if j.val < 242 then [(56,true),(9,false),(12,false)] else [(56,false),(50,false),(15,false)])) else
  (if j.val < 245 then (if j.val < 244 then [(41,false),(48,false),(14,false)] else [(41,false),(48,false),(15,false)]) else
  (if j.val < 246 then [(41,false),(49,false),(15,false)] else [(41,false),(50,false),(15,false)])))) else
  (if j.val < 253 then (if j.val < 250 then (if j.val < 248 then [(42,false),(50,false),(15,false)] else
  (if j.val < 249 then [(45,false),(50,false),(15,false)] else [(0,false),(8,false)])) else
  (if j.val < 251 then [(0,true),(8,true)] else
  (if j.val < 252 then [(1,false),(9,false)] else [(1,true),(9,true)]))) else
  (if j.val < 256 then (if j.val < 254 then [(2,false),(10,false)] else
  (if j.val < 255 then [(2,true),(10,true)] else [(3,false),(11,false)])) else
  (if j.val < 258 then (if j.val < 257 then [(3,true),(11,true)] else [(4,false),(12,false)]) else
  (if j.val < 259 then [(4,true),(12,true)] else [(5,false),(13,false)])))))) else
  (if j.val < 286 then (if j.val < 273 then (if j.val < 266 then (if j.val < 263 then (if j.val < 261 then [(5,true),(13,true)] else
  (if j.val < 262 then [(6,false),(14,false)] else [(6,true),(14,true)])) else
  (if j.val < 264 then [(7,false),(15,false)] else
  (if j.val < 265 then [(7,true),(15,true)] else [(57,false),(12,true)]))) else
  (if j.val < 269 then (if j.val < 267 then [(57,false),(12,false),(15,true)] else
  (if j.val < 268 then [(57,true),(12,false),(15,false)] else [(58,false),(13,true)])) else
  (if j.val < 271 then (if j.val < 270 then [(58,false),(13,false),(15,true)] else [(58,true),(13,false),(15,false)]) else
  (if j.val < 272 then [(59,false),(14,true)] else [(59,false),(14,false),(15,true)])))) else
  (if j.val < 279 then (if j.val < 276 then (if j.val < 274 then [(59,true),(14,false),(15,false)] else
  (if j.val < 275 then [(0,false),(8,false),(9,false)] else [(0,true),(8,true),(9,false)])) else
  (if j.val < 277 then [(1,false),(9,false),(0,true)] else
  (if j.val < 278 then [(1,true),(9,true),(0,true)] else [(2,false),(10,false),(0,true)]))) else
  (if j.val < 282 then (if j.val < 280 then [(60,false),(1,false)] else
  (if j.val < 281 then [(60,false),(1,true),(11,true)] else [(60,true),(1,true),(11,false)])) else
  (if j.val < 284 then (if j.val < 283 then [(2,true),(10,true),(0,true)] else [(3,false),(11,false),(0,true)]) else
  (if j.val < 285 then [(61,false),(1,false)] else [(61,false),(1,true),(2,false)]))))) else
  (if j.val < 299 then (if j.val < 292 then (if j.val < 289 then (if j.val < 287 then [(61,true),(1,true),(2,true)] else
  (if j.val < 288 then [(3,true),(11,true),(0,true)] else [(4,false),(12,false),(0,true)])) else
  (if j.val < 290 then [(4,true),(12,true),(0,true)] else
  (if j.val < 291 then [(5,false),(13,false),(0,true)] else [(5,true),(13,true),(0,true)]))) else
  (if j.val < 295 then (if j.val < 293 then [(6,false),(14,false),(0,true)] else
  (if j.val < 294 then [(6,true),(14,true),(0,true)] else [(7,false),(15,false),(0,true)])) else
  (if j.val < 297 then (if j.val < 296 then [(7,true),(15,true),(0,true)] else [(62,false),(1,false)]) else
  (if j.val < 298 then [(62,false),(1,true),(12,true)] else [(62,true),(1,true),(12,false)])))) else
  (if j.val < 305 then (if j.val < 302 then (if j.val < 300 then [(63,false),(1,false)] else
  (if j.val < 301 then [(63,false),(1,true),(13,true)] else [(63,true),(1,true),(13,false)])) else
  (if j.val < 303 then [(64,false),(1,false)] else
  (if j.val < 304 then [(64,false),(1,true),(14,true)] else [(64,true),(1,true),(14,false)]))) else
  (if j.val < 308 then (if j.val < 306 then [(65,false),(1,false)] else
  (if j.val < 307 then [(65,false),(1,true),(3,false)] else [(65,true),(1,true),(3,true)])) else
  (if j.val < 310 then (if j.val < 309 then [(66,false),(1,false)] else [(66,false),(1,true),(4,false)]) else
  (if j.val < 311 then [(66,true),(1,true),(4,true)] else [(67,false),(1,false)]))))))) else
  (if j.val < 364 then (if j.val < 338 then (if j.val < 325 then (if j.val < 318 then (if j.val < 315 then (if j.val < 313 then [(67,false),(1,true),(5,false)] else
  (if j.val < 314 then [(67,true),(1,true),(5,true)] else [(0,false),(8,false),(10,false)])) else
  (if j.val < 316 then [(0,true),(8,true),(10,false)] else
  (if j.val < 317 then [(68,false),(2,false)] else [(68,false),(2,true),(12,true)]))) else
  (if j.val < 321 then (if j.val < 319 then [(68,true),(2,true),(12,false)] else
  (if j.val < 320 then [(69,false),(2,false)] else [(69,false),(2,true),(3,false)])) else
  (if j.val < 323 then (if j.val < 322 then [(69,true),(2,true),(3,true)] else [(70,false),(2,false)]) else
  (if j.val < 324 then [(70,false),(2,true),(13,true)] else [(70,true),(2,true),(13,false)])))) else
  (if j.val < 331 then (if j.val < 328 then (if j.val < 326 then [(71,false),(2,false)] else
  (if j.val < 327 then [(71,false),(2,true),(14,true)] else [(71,true),(2,true),(14,false)])) else
  (if j.val < 329 then [(72,false),(2,false)] else
  (if j.val < 330 then [(72,false),(2,true),(4,false)] else [(72,true),(2,true),(4,true)]))) else
  (if j.val < 334 then (if j.val < 332 then [(73,false),(2,false)] else
  (if j.val < 333 then [(73,false),(2,true),(5,false)] else [(73,true),(2,true),(5,true)])) else
  (if j.val < 336 then (if j.val < 335 then [(0,false),(8,false),(11,false)] else [(0,true),(8,true),(11,false)]) else
  (if j.val < 337 then [(74,false),(3,false)] else [(74,false),(3,true),(13,true)]))))) else
  (if j.val < 351 then (if j.val < 344 then (if j.val < 341 then (if j.val < 339 then [(74,true),(3,true),(13,false)] else
  (if j.val < 340 then [(75,false),(3,false)] else [(75,false),(3,true),(4,false)])) else
  (if j.val < 342 then [(75,true),(3,true),(4,true)] else
  (if j.val < 343 then [(76,false),(3,false)] else [(76,false),(3,true),(14,true)]))) else
  (if j.val < 347 then (if j.val < 345 then [(76,true),(3,true),(14,false)] else
  (if j.val < 346 then [(77,false),(3,false)] else [(77,false),(3,true),(5,false)])) else
  (if j.val < 349 then (if j.val < 348 then [(77,true),(3,true),(5,true)] else [(0,false),(8,false),(12,false)]) else
  (if j.val < 350 then [(0,true),(8,true),(12,false)] else [(78,false),(4,false)])))) else
  (if j.val < 357 then (if j.val < 354 then (if j.val < 352 then [(78,false),(4,true),(14,true)] else
  (if j.val < 353 then [(78,true),(4,true),(14,false)] else [(79,false),(4,false)])) else
  (if j.val < 355 then [(79,false),(4,true),(5,false)] else
  (if j.val < 356 then [(79,true),(4,true),(5,true)] else [(1,false),(9,false),(10,false)]))) else
  (if j.val < 360 then (if j.val < 358 then [(1,true),(9,true),(10,false)] else
  (if j.val < 359 then [(2,false),(10,false),(1,true)] else [(2,true),(10,true),(1,true)])) else
  (if j.val < 362 then (if j.val < 361 then [(3,false),(11,false),(1,true)] else [(3,true),(11,true),(1,true)]) else
  (if j.val < 363 then [(4,false),(12,false),(1,true)] else [(4,true),(12,true),(1,true)])))))) else
  (if j.val < 390 then (if j.val < 377 then (if j.val < 370 then (if j.val < 367 then (if j.val < 365 then [(5,false),(13,false),(1,true)] else
  (if j.val < 366 then [(5,true),(13,true),(1,true)] else [(6,false),(14,false),(1,true)])) else
  (if j.val < 368 then [(6,true),(14,true),(1,true)] else
  (if j.val < 369 then [(7,false),(15,false),(1,true)] else [(7,true),(15,true),(1,true)]))) else
  (if j.val < 373 then (if j.val < 371 then [(1,false),(9,false),(11,false)] else
  (if j.val < 372 then [(1,true),(9,true),(11,false)] else [(1,false),(9,false),(12,false)])) else
  (if j.val < 375 then (if j.val < 374 then [(1,true),(9,true),(12,false)] else [(2,false),(10,false),(11,false)]) else
  (if j.val < 376 then [(2,true),(10,true),(11,false)] else [(3,false),(11,false),(2,true)])))) else
  (if j.val < 383 then (if j.val < 380 then (if j.val < 378 then [(3,true),(11,true),(2,true)] else
  (if j.val < 379 then [(4,false),(12,false),(2,true)] else [(4,true),(12,true),(2,true)])) else
  (if j.val < 381 then [(5,false),(13,false),(2,true)] else
  (if j.val < 382 then [(5,true),(13,true),(2,true)] else [(6,false),(14,false),(2,true)]))) else
  (if j.val < 386 then (if j.val < 384 then [(6,true),(14,true),(2,true)] else
  (if j.val < 385 then [(7,false),(15,false),(2,true)] else [(7,true),(15,true),(2,true)])) else
  (if j.val < 388 then (if j.val < 387 then [(2,false),(10,false),(12,false)] else [(2,true),(10,true),(12,false)]) else
  (if j.val < 389 then [(3,false),(11,false),(12,false)] else [(3,true),(11,true),(12,false)]))))) else
  (if j.val < 403 then (if j.val < 396 then (if j.val < 393 then (if j.val < 391 then [(4,false),(12,false),(3,true)] else
  (if j.val < 392 then [(4,true),(12,true),(3,true)] else [(5,false),(13,false),(3,true)])) else
  (if j.val < 394 then [(5,true),(13,true),(3,true)] else
  (if j.val < 395 then [(6,false),(14,false),(3,true)] else [(6,true),(14,true),(3,true)]))) else
  (if j.val < 399 then (if j.val < 397 then [(7,false),(15,false),(3,true)] else
  (if j.val < 398 then [(7,true),(15,true),(3,true)] else [(80,false),(3,false)])) else
  (if j.val < 401 then (if j.val < 400 then [(80,false),(3,true),(15,true)] else [(80,true),(3,true),(15,false)]) else
  (if j.val < 402 then [(81,false),(3,false)] else [(81,false),(3,true),(6,false)])))) else
  (if j.val < 409 then (if j.val < 406 then (if j.val < 404 then [(81,true),(3,true),(6,true)] else
  (if j.val < 405 then [(82,false),(4,false)] else [(82,false),(4,true),(15,true)])) else
  (if j.val < 407 then [(82,true),(4,true),(15,false)] else
  (if j.val < 408 then [(83,false),(4,false)] else [(83,false),(4,true),(6,false)]))) else
  (if j.val < 412 then (if j.val < 410 then [(83,true),(4,true),(6,true)] else
  (if j.val < 411 then [(84,false),(5,false)] else [(84,false),(5,true),(15,true)])) else
  (if j.val < 414 then (if j.val < 413 then [(84,true),(5,true),(15,false)] else [(85,false),(5,false)]) else
  (if j.val < 415 then [(85,false),(5,true),(6,false)] else [(85,true),(5,true),(6,true)])))))))))
end FixedNumericLower

end P06.Tail


