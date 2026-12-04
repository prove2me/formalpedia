-- Prove2me | Definitions.hex_74.hex_d9.Def_MinDegST_GreedyProgram
-- name    : MinDegST_GreedyProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T11:00:30.47534+00:00
-- url     : https://prove2.me/theorems/74d9c18c-e19b-5e6b-ac6b-88159f1525c0
-- title:
--   A bucket-list program for a greedy independent set, and its abstract algorithm
-- statement:
--   `mainPart` is a program in the language of `Def_MinDegST_RAMStmt`. On a relocated adjacency-list input it records where each vertex's record starts, puts the vertices into linked lists indexed by degree, and scans the lists by increasing degree, taking a vertex when none of its neighbours has been taken.
--
--   The abstract side: `A v` is the adjacency list of vertex `v`; `len A v` its length; `off A v` the offset of the record of `v` among the records; `bk A v d` the vertices below `v` of degree `d`, largest first; `ordUp n A d` the concatenation of the buckets of degree below `d`; `greedy A P` the list obtained by going through `P` and appending a vertex when no vertex of its adjacency list is already in the list. `wl` and `wb` are the cost potentials used in the time bound, `L` the input length and `H` the start of the scratch memory.
--
--   `Good n A V B σ0` collects the assumptions: every degree is below `n`, every neighbour is below `n`, the bound `V` is at least `H + 6n + 40`, the relocation address `B` is at least `64`, and `σ0` holds `n` at address `1` and for each vertex its degree followed by its neighbours from address `3 + off A v`.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), Lemma 17.5; program for the greedy independent set

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The program for Lemma 17.5 (greedy independent set, vertices taken by nondecreasing degree through
bucket linked lists), the abstract algorithm it implements, and the hypotheses on its relocated input.
`A v` is the adjacency list of vertex `v`. -/

set_option autoImplicit false

namespace MinDegST.Greedy

open MinDegST.RAM

def setup : Stmt :=
  .seq (.const 3 1) <| .seq (.add 2 1 3) <| .seq (.load 2 2) <| .seq (.add 4 1 0) <|
  .seq (.const 9 32) <| .seq (.add 4 4 9) <| .seq (.add 5 4 2) <| .seq (.add 6 5 2) <|
  .seq (.add 7 6 2) <| .seq (.add 8 7 2) <| .seq (.const 19 0) <| .seq (.const 9 0) <|
  .seq (.const 10 3) (.const 17 0)

def body1 : Stmt :=
  .seq (.add 12 4 9) <| .seq (.store 12 10) <| .seq (.add 12 1 10) <| .seq (.load 11 12) <|
  .seq (.add 10 10 11) <| .seq (.add 10 10 3) <| .seq (.add 12 5 11) <| .seq (.load 13 12) <|
  .seq (.add 14 6 9) <| .seq (.store 14 13) <| .seq (.add 15 9 3) <| .seq (.store 12 15)
  (.add 9 9 3)

def nbody : Stmt :=
  .seq (.add 12 1 10) <| .seq (.load 13 12) <| .seq (.add 12 7 13) <| .seq (.load 13 12) <|
  .seq (.add 16 16 13) (.add 10 10 3)

def pick : Stmt :=
  .seq (.add 12 7 9) <| .seq (.store 12 3) <| .seq (.add 17 17 3) <| .seq (.add 12 8 17)
  (.store 12 9)

def vbody : Stmt :=
  .seq (.sub 9 14 3) <| .seq (.add 12 4 9) <| .seq (.load 10 12) <| .seq (.add 12 1 10) <|
  .seq (.load 15 12) <| .seq (.add 10 10 3) <| .seq (.add 18 10 15) <| .seq (.const 16 0) <|
  .seq (.whilelt 10 18 nbody) <| .seq (.ifle 16 19 pick .skip) <| .seq (.add 12 6 9)
  (.load 14 12)

def body2 : Stmt :=
  .seq (.add 12 5 11) <| .seq (.load 14 12) <| .seq (.whilelt 19 14 vbody) (.add 11 11 3)

def mainPart : Stmt :=
  .seq setup <| .seq (.whilelt 9 2 body1) <| .seq (.const 11 0) <|
  .seq (.whilelt 11 2 body2) <| .seq (.store 8 17) (.copy 1 8)

/-- Degree of `v`. -/
def len (A : ℕ → List ℕ) (v : ℕ) : ℕ := (A v).length

/-- Offset of the record of vertex `v` among the adjacency records. -/
def off (A : ℕ → List ℕ) (v : ℕ) : ℕ := ((List.range v).map fun w => len A w + 1).sum

/-- Bucket `d` after inserting the vertices `< v` (at the head). -/
def bk (A : ℕ → List ℕ) (v d : ℕ) : List ℕ := ((List.range v).filter fun w => len A w = d).reverse

/-- The processing order of the vertices of degree `< d`. -/
def ordUp (n : ℕ) (A : ℕ → List ℕ) (d : ℕ) : List ℕ := (List.range d).flatMap fun e => bk A n e

/-- One greedy step: take `v` if no neighbour of `v` has been taken. -/
def gstep (A : ℕ → List ℕ) (S : List ℕ) (v : ℕ) : List ℕ := if (∀ w ∈ A v, w ∉ S) then S ++ [v] else S

/-- The greedy independent set along the order `P`. -/
def greedy (A : ℕ → List ℕ) (P : List ℕ) : List ℕ := P.foldl (gstep A) []

/-- Cost potential of processing the vertices of `l`. -/
def wl (A : ℕ → List ℕ) (l : List ℕ) : ℕ := (l.map fun v => 8 * len A v + 19).sum

/-- Cost potential of processing the buckets `≥ d`. -/
def wb (n : ℕ) (A : ℕ → List ℕ) (d : ℕ) : ℕ :=
  ((List.range' d (n - d)).map fun e => wl A (bk A n e) + 6).sum

/-- Length of the input. -/
def L (n : ℕ) (A : ℕ → List ℕ) : ℕ := 2 + off A n

/-- Start of the scratch memory. -/
def H (n : ℕ) (A : ℕ → List ℕ) (B : ℕ) : ℕ := B + L n A + 32

/-- The hypotheses on the instance, on the relocated input `σ0` and on the word bound. -/
structure Good (n : ℕ) (A : ℕ → List ℕ) (V : ℕ) (B : ℕ) (σ0 : Regs) : Prop where
  deg_lt : ∀ v < n, len A v < n
  nb_lt : ∀ v < n, ∀ w ∈ A v, w < n
  bound : H n A B + 6 * n + 40 ≤ V
  base : 64 ≤ B
  inp_n : σ0 1 = (n : ℤ)
  inp_deg : ∀ v < n, σ0 (3 + off A v) = (len A v : ℤ)
  inp_nb : ∀ v < n, ∀ j (hj : j < len A v), σ0 (3 + off A v + 1 + j) = (((A v)[j]'hj : ℕ) : ℤ)

end MinDegST.Greedy


