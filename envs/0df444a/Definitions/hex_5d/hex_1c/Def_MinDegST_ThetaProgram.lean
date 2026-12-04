-- Prove2me | Definitions.hex_5d.hex_1c.Def_MinDegST_ThetaProgram
-- name    : MinDegST_ThetaProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T13:18:43.908747+00:00
-- url     : https://prove2.me/theorems/5d1c315a-d389-57b5-8f24-0eaa74e6325b
-- title:
--   Program and data for the θ-molecular decomposition of a forest
-- statement:
--   Definitions used to prove Lemma 14.3. A program in the structured register-machine language `MinDegST.RAM.Stmt` reads a forest given by its edge list and writes a list of molecules; the bundle also defines the adjacency lists built from the edge list, the data of a breadth-first rooted forest (order, parents, subtree sizes), the centre chosen in a large tree, the abstract list of molecules the program is meant to write, and its output encoding.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); program and abstract data for Lemma 14.3

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The program for Lemma 14.3 (θ-molecular decomposition of a forest), the data of a breadth-first
rooted forest, and the abstract list of molecules the program writes. `A v` is the adjacency list of the
vertex `v`; vertices are the numbers `< n`. -/

set_option autoImplicit false

namespace MinDegST.Theta

open MinDegST.RAM

/-! ## Abstract data -/

/-- Put `y` at the head of the list of `x`. -/
def push (A : ℕ → List ℕ) (x y : ℕ) : ℕ → List ℕ := Function.update A x (y :: A x)

/-- The adjacency lists built from an edge list, each new neighbour at the head. -/
def adjOf (es : List (ℕ × ℕ)) : ℕ → List ℕ :=
  es.foldl (fun A e => push (push A e.1 e.2) e.2 e.1) (fun _ => [])

/-- The children of `v`: its neighbours other than its parent `par v`. -/
def ch (A : ℕ → List ℕ) (par : ℕ → ℕ) (v : ℕ) : List ℕ := (A v).filter fun w => w ≠ par v

/-- `T` is the breadth-first order of the tree containing `r`, rooted at `r`, with parents `par`
(the root has the dummy parent `n`). -/
structure Rooted (n : ℕ) (A : ℕ → List ℕ) (r : ℕ) (T : List ℕ) (par : ℕ → ℕ) : Prop where
  nodup : T.Nodup
  lt : ∀ v ∈ T, v < n
  eq : T = r :: T.flatMap (ch A par)
  par_root : par r = n
  par_child : ∀ v ∈ T, ∀ w ∈ ch A par v, par w = v
  order : T.Pairwise fun a b => a ∉ ch A par b

/-- A rooted structure for every root `r < n`: order `T r`, parents `P r`, subtree sizes `S r`;
two roots in the same tree have the same vertex set. -/
structure Inst (n : ℕ) (A : ℕ → List ℕ) (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ) : Prop where
  anodup : ∀ v < n, (A v).Nodup
  rooted : ∀ r < n, Rooted n A r (T r) (P r)
  size : ∀ r < n, ∀ v ∈ T r, S r v = 1 + ((ch A (P r) v).map (S r)).sum
  size_le : ∀ r < n, ∀ v ∈ T r, S r v ≤ n
  comp : ∀ r < n, ∀ s ∈ T r, ∀ v, v ∈ T s ↔ v ∈ T r

/-- The centre chosen in the tree of `s`: the last vertex in breadth-first order whose subtree has at
least half of the tree. -/
def cent (T : ℕ → List ℕ) (S : ℕ → ℕ → ℕ) (s : ℕ) : ℕ :=
  ((T s).filter fun v => (T s).length ≤ 2 * S s v).getLastD s

/-- The molecule `(0, v, parent v)` if the subtree of `v` has at most `θ` vertices and the subtree of
its parent has more. -/
def cut (P S : ℕ → ℕ → ℕ) (θ c v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if S c v ≤ θ ∧ θ < S c (P c v) then some (0, v, P c v) else none

/-- The molecules `(tag, x, y)` of the tree of `s`: tag `1` is a special molecule with root `x = y`,
tag `0` the normal molecule of the edge `(x, y)`. -/
def compOut (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ) (θ s : ℕ) : List (ℕ × ℕ × ℕ) :=
  if (T s).length ≤ 2 * θ then [(1, (T s).getLastD s, (T s).getLastD s)]
  else ((T (cent T S s)).drop 1).filterMap (cut P S θ (cent T S s))

/-- The molecules of the trees whose least vertex is `< s`. -/
def outUpto (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ) (θ s : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range s).flatMap fun t => if (∀ t' < t, t ∉ T t') then compOut T P S θ t else []

/-- The output format: the number of molecules, then three entries per molecule. -/
def encode (l : List (ℕ × ℕ × ℕ)) : List ℤ :=
  (l.length : ℤ) :: l.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]

/-! ## The program

Registers: `R2 = 1`, `R3 = n`, `R4 = θ`, `R5 = m`, `R6 … R12` the bases of the arrays
`head, next, val, par, size, order, done`, `R13` the output buffer, `R14` the output pointer,
`R15` the number of molecules, `R16 = 0`, `R17 = 2θ`. -/

def setup : Stmt :=
  .seq (.const 2 1) <| .seq (.const 16 0) <| .seq (.add 20 1 2) <| .seq (.load 3 20) <|
  .seq (.add 20 20 2) <| .seq (.add 20 20 2) <| .seq (.load 4 20) <| .seq (.add 20 20 2) <|
  .seq (.load 5 20) <| .seq (.add 21 20 2) <| .seq (.add 6 1 0) <| .seq (.const 20 32) <|
  .seq (.add 6 6 20) <| .seq (.add 7 6 3) <| .seq (.add 20 3 3) <| .seq (.add 8 7 20) <|
  .seq (.add 9 8 20) <| .seq (.add 10 9 3) <| .seq (.add 11 10 3) <| .seq (.add 12 11 3) <|
  .seq (.const 20 40) <| .seq (.add 13 12 3) <| .seq (.add 13 13 20) <| .seq (.const 20 2) <|
  .seq (.add 14 13 20) <| .seq (.const 15 0) <| .seq (.add 17 4 4) <| .seq (.const 18 0) <|
  .add 19 5 5

/-- Insert the neighbour in register `y` at the head of the list of the vertex in register `x`,
using the entry number in register `18`. -/
def link (x y : ℕ) : Stmt :=
  .seq (.add 24 8 18) <| .seq (.store 24 y) <| .seq (.add 25 6 x) <| .seq (.load 26 25) <|
  .seq (.add 24 7 18) <| .seq (.store 24 26) <| .seq (.add 27 18 2) <| .seq (.store 25 27) <|
  .add 18 18 2

def buildBody : Stmt :=
  .seq (.load 22 21) <| .seq (.add 21 21 2) <| .seq (.load 23 21) <| .seq (.add 21 21 2) <|
  .seq (link 22 23) (link 23 22)

def enqueue : Stmt :=
  .seq (.add 24 11 29) <| .seq (.store 24 27) <| .seq (.add 24 9 27) <| .seq (.store 24 22) <|
  .seq (.add 24 10 27) <| .seq (.store 24 2) <| .add 29 29 2

def scanBody : Stmt :=
  .seq (.sub 26 25 2) <| .seq (.add 24 8 26) <| .seq (.load 27 24) <| .seq (.add 24 7 26) <|
  .seq (.load 25 24) <| .ifle 27 23 (.ifle 23 27 .skip enqueue) enqueue

def bfsBody : Stmt :=
  .seq (.add 24 11 28) <| .seq (.load 22 24) <| .seq (.add 24 9 22) <| .seq (.load 23 24) <|
  .seq (.add 24 6 22) <| .seq (.load 25 24) <| .seq (.whilelt 16 25 scanBody) (.add 28 28 2)

/-- Breadth-first search from the vertex in register `20`. -/
def bfs : Stmt :=
  .seq (.store 11 20) <| .seq (.add 24 9 20) <| .seq (.store 24 3) <| .seq (.add 24 10 20) <|
  .seq (.store 24 2) <| .seq (.const 28 0) <| .seq (.const 29 1) <| .whilelt 28 29 bfsBody

def sizeBody : Stmt :=
  .seq (.sub 28 28 2) <| .seq (.add 24 11 28) <| .seq (.load 22 24) <| .seq (.add 24 12 22) <|
  .seq (.store 24 2) <| .seq (.add 24 9 22) <| .seq (.load 23 24) <| .seq (.add 24 10 22) <|
  .seq (.load 25 24) <| .seq (.add 24 10 23) <| .seq (.load 26 24) <| .seq (.add 26 26 25) <|
  .store 24 26

/-- Subtree sizes, scanning the order backwards; also marks the vertices done. -/
def sizes : Stmt :=
  .seq (.copy 28 29) <| .seq (.whilelt 2 28 sizeBody) <| .seq (.load 22 11) <|
  .seq (.add 24 12 22) (.store 24 2)

/-- Append the molecule (registers `t`, `x`, `y`). -/
def emit (t x y : ℕ) : Stmt :=
  .seq (.store 14 t) <| .seq (.add 14 14 2) <| .seq (.store 14 x) <| .seq (.add 14 14 2) <|
  .seq (.store 14 y) <| .seq (.add 14 14 2) <| .add 15 15 2

def special : Stmt :=
  .seq (.sub 24 29 2) <| .seq (.add 24 11 24) <| .seq (.load 22 24) <| emit 2 22 22

def centBody : Stmt :=
  .seq (.add 24 11 28) <| .seq (.load 22 24) <| .seq (.add 24 10 22) <| .seq (.load 25 24) <|
  .seq (.add 25 25 25) <| .seq (.ifle 29 25 (.copy 20 22) .skip) <| .add 28 28 2

def cutBody : Stmt :=
  .seq (.add 24 11 28) <| .seq (.load 22 24) <| .seq (.add 24 9 22) <| .seq (.load 23 24) <|
  .seq (.add 24 10 22) <| .seq (.load 25 24) <| .seq (.add 24 10 23) <| .seq (.load 26 24) <|
  .seq (.ifle 25 4 (.ifle 26 4 .skip (emit 16 22 23)) .skip) <| .add 28 28 2

def large : Stmt :=
  .seq (.const 28 0) <| .seq (.whilelt 28 29 centBody) <| .seq bfs <| .seq sizes <|
  .seq (.const 28 1) <| .whilelt 28 29 cutBody

def handle : Stmt :=
  .seq (.copy 20 18) <| .seq bfs <| .seq sizes <| .ifle 29 17 special large

def mainBody : Stmt :=
  .seq (.add 24 12 18) <| .seq (.load 22 24) <| .seq (.ifle 22 16 handle .skip) <| .add 18 18 2

def finish : Stmt :=
  .seq (.add 24 13 2) <| .seq (.store 24 15) <| .seq (.sub 24 14 13) <| .seq (.sub 24 24 2) <|
  .seq (.store 13 24) <| .copy 1 13

def mainPart : Stmt :=
  .seq setup <| .seq (.whilelt 18 19 buildBody) <| .seq (.const 18 0) <|
  .seq (.whilelt 18 3 mainBody) finish

def prog : Stmt := .seq relocate (.seq mainPart writeOut)

end MinDegST.Theta


