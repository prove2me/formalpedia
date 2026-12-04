-- Prove2me | Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
-- name    : MinDegST_RegionProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:08.695414+00:00
-- url     : https://prove2.me/theorems/5cdfa153-2bd7-5279-9a5b-9c6456bca2c3
-- title:
--   Programs and data for computing reducible regions of molecules
-- statement:
--   Definitions used to prove Lemma 14.6. It contains programs in the structured register-machine language `MinDegST.RAM.Stmt` (breadth-first search of a molecule, a union-find based merging of path classes, and the two complete programs, for one molecule's local data and for a whole graph with a list of molecules), the abstract merging procedure on a rooted tree that they implement (regions, merge step, final state), the memory invariants relating machine states to abstract data, and the input and output layouts.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); program and abstract data for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Relation

/-! The programs computing the reducible regions of molecules (Lemma 14.6), the abstract region
procedure on a rooted tree that they implement, the memory invariants of their subroutines and their
input and output layouts. Vertices are the numbers `< n`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## The core procedure for one molecule -/

/-- Walk from `R42` to the root of its union-find class. -/
def findBody : Stmt :=
  .seq (.add 44 11 42) <| .seq (.load 45 44) <| .seq (.add 46 42 3) <|
  .ifle 45 46 (.ifle 46 45 (.const 43 0) (.sub 42 45 3)) (.sub 42 45 3)

def find : Stmt := .seq (.const 43 1) (.whilelt 19 43 findBody)

/-- Make the node `R61` a covered singleton and enqueue it. -/
def cover : Stmt :=
  .seq (.add 62 11 61) <| .seq (.add 64 61 3) <| .seq (.store 62 64) <|
  .seq (.add 62 12 61) <| .seq (.store 62 3) <| .seq (.add 62 13 61) <| .seq (.store 62 61) <|
  .seq (.add 62 15 41) <| .seq (.store 62 61) (.add 41 41 3)

/-- Union the classes with roots `R59` and `R42`; the top of the result is the top of `R42`. -/
def union : Stmt :=
  .seq (.add 62 12 59) <| .seq (.load 63 62) <| .seq (.add 64 12 42) <| .seq (.load 65 64) <|
  .seq (.add 66 63 65) <|
  .ifle 63 65
    (.seq (.add 67 11 59) <| .seq (.add 68 42 3) <| .seq (.store 67 68) (.store 64 66))
    (.seq (.add 67 11 42) <| .seq (.add 68 59 3) <| .seq (.store 67 68) <| .seq (.store 62 66) <|
      .seq (.add 69 13 42) <| .seq (.load 70 69) <| .seq (.add 67 13 59) (.store 67 70))

/-- Choose the class with the deeper top (`R59`), and its top `R60`. -/
def pickDeep : Stmt :=
  .seq (.add 55 13 53) <| .seq (.load 55 55) <| .seq (.add 56 13 54) <| .seq (.load 56 56) <|
  .seq (.add 57 10 55) <| .seq (.load 57 57) <| .seq (.add 58 10 56) <| .seq (.load 58 58) <|
  .ifle 58 57 (.seq (.copy 59 53) (.copy 60 55)) (.seq (.copy 59 54) (.copy 60 56))

def mstep : Stmt :=
  .seq pickDeep <| .seq (.add 61 9 60) <| .seq (.load 61 61) <| .seq (.sub 61 61 3) <|
  .seq (.add 62 11 61) <| .seq (.load 63 62) <| .seq (.ifle 63 19 cover .skip) <|
  .seq (.copy 42 61) <| .seq find union

def mergeBody : Stmt :=
  .seq (.copy 42 50) <| .seq find <| .seq (.copy 53 42) <| .seq (.copy 42 51) <| .seq find <|
  .seq (.copy 54 42) <| .ifle 53 54 (.ifle 54 53 (.const 52 0) mstep) mstep

/-- Merge the classes along the forest path between the covered nodes `R50` and `R51`. -/
def merge : Stmt := .seq (.const 52 1) (.whilelt 19 52 mergeBody)

def bfsKid : Stmt :=
  .seq (.add 40 9 38) <| .seq (.add 39 33 3) <| .seq (.store 40 39) <|
  .seq (.add 40 10 38) <| .seq (.store 40 36) <| .seq (.add 40 8 38) <| .seq (.store 40 20) <|
  .seq (.add 40 14 31) <| .seq (.store 40 38) (.add 31 31 3)

def bfsNb : Stmt :=
  .seq (.load 38 37) <| .seq (.add 39 38 3) <|
  .seq (.ifle 39 35 (.ifle 35 39 .skip bfsKid) bfsKid) <|
  .seq (.add 40 37 3) (.load 37 40)

def bfsNode : Stmt :=
  .seq (.add 34 14 32) <| .seq (.load 33 34) <| .seq (.add 34 9 33) <| .seq (.load 35 34) <|
  .seq (.add 34 10 33) <| .seq (.load 36 34) <| .seq (.add 36 36 3) <| .seq (.add 34 6 33) <|
  .seq (.load 37 34) <| .seq (.whilelt 19 37 bfsNb) (.add 32 32 3)

def bfsInit : Stmt :=
  .seq (.store 14 25) <| .seq (.add 34 9 25) <| .seq (.store 34 26) <|
  .seq (.add 34 10 25) <| .seq (.store 34 19) <| .seq (.add 34 8 25) <| .seq (.store 34 20) <|
  .seq (.const 31 1) (.const 32 0)

/-- Breadth-first search of the molecule from `R25`, parent code of the root `R26`. -/
def bfs : Stmt := .seq bfsInit (.whilelt 32 31 bfsNode)

def initBody : Stmt :=
  .seq (.add 34 14 32) <| .seq (.load 33 34) <| .seq (.add 34 7 33) <| .seq (.load 35 34) <|
  .seq (.ifle 35 24 (.seq (.copy 61 33) cover) .skip) (.add 32 32 3)

def initCov : Stmt := .seq (.const 32 0) <| .seq (.const 41 0) (.whilelt 32 31 initBody)

def scanBody : Stmt :=
  .seq (.load 74 73) <| .seq (.add 75 8 74) <| .seq (.load 76 75) <|
  .seq (.ifle 76 20 (.ifle 20 76
    (.seq (.add 75 11 74) <| .seq (.load 76 75) <|
      .ifle 76 19 .skip (.seq (.copy 50 72) <| .seq (.copy 51 74) merge)) .skip) .skip) <|
  .seq (.add 75 73 3) (.load 73 75)

def procBody : Stmt :=
  .seq (.add 72 15 71) <| .seq (.load 72 72) <| .seq (.add 73 5 72) <| .seq (.load 73 73) <|
  .seq (.whilelt 19 73 scanBody) (.add 71 71 3)

def process : Stmt := .seq (.const 71 0) (.whilelt 71 41 procBody)

def memAdd : Stmt :=
  .seq (.copy 42 72) <| .seq find <| .seq (.add 75 16 42) <| .seq (.load 76 75) <|
  .seq (.add 77 17 72) <| .seq (.store 77 76) <| .seq (.add 78 72 3) (.store 75 78)

def memBody : Stmt :=
  .seq (.add 72 14 71) <| .seq (.load 72 72) <| .seq (.add 75 11 72) <| .seq (.load 76 75) <|
  .seq (.ifle 76 19 .skip memAdd) (.add 71 71 3)

def members : Stmt := .seq (.const 71 0) (.whilelt 71 31 memBody)

def outMem : Stmt :=
  .seq (.sub 74 73 3) <| .seq (.store 22 74) <| .seq (.add 22 22 3) <| .seq (.add 75 17 74)
  (.load 73 75)

def emitClass : Stmt :=
  .seq (.add 75 12 72) <| .seq (.load 76 75) <| .seq (.store 22 76) <| .seq (.add 22 22 3) <|
  .seq (.add 23 23 3) <| .seq (.add 73 16 72) <| .seq (.load 73 73) (.whilelt 19 73 outMem)

def emitBody : Stmt :=
  .seq (.add 72 14 71) <| .seq (.load 72 72) <| .seq (.add 75 11 72) <| .seq (.load 76 75) <|
  .seq (.add 77 72 3) <|
  .seq (.ifle 76 77 (.ifle 77 76 emitClass .skip) .skip) (.add 71 71 3)

def emit : Stmt := .seq (.const 71 0) (.whilelt 71 31 emitBody)

/-- The region procedure on one molecule. -/
def core : Stmt := .seq bfs <| .seq initCov <| .seq process <| .seq members emit

/-! ## Parsing, set-up and output -/

/-- Push `R81` onto the list whose head cell is `R80`. -/
def push : Stmt :=
  .seq (.store 21 81) <| .seq (.add 82 21 3) <| .seq (.load 83 80) <| .seq (.store 82 83) <|
  .seq (.store 80 21) (.add 21 82 3)

def setup : Stmt :=
  .seq (.const 3 1) <| .seq (.const 19 0) <| .seq (.add 4 1 3) <| .seq (.load 2 4) <|
  .seq (.add 4 1 0) <| .seq (.const 25 32) <| .seq (.add 4 4 25) <|
  .seq (.copy 5 4) <| .seq (.add 6 5 2) <| .seq (.add 7 6 2) <| .seq (.add 8 7 2) <|
  .seq (.add 9 8 2) <| .seq (.add 10 9 2) <| .seq (.add 11 10 2) <| .seq (.add 12 11 2) <|
  .seq (.add 13 12 2) <| .seq (.add 14 13 2) <| .seq (.add 15 14 2) <| .seq (.add 16 15 2) <|
  .seq (.add 17 16 2) <| .seq (.add 18 17 2) <| .seq (.add 21 18 2) <| .seq (.add 21 21 2) <|
  .seq (.const 25 8) <| .seq (.add 21 21 25) <| .seq (.const 25 2) <| .seq (.add 22 18 25)
  (.const 23 0)

def finish : Stmt :=
  .seq (.add 30 18 3) <| .seq (.store 30 23) <| .seq (.sub 31 22 18) <| .seq (.sub 31 31 3) <|
  .seq (.store 18 31) (.copy 1 18)

/-! ### Part 1: the local data of one molecule -/

def nbrBody : Stmt :=
  .seq (.load 81 38) <| .seq push <| .seq (.add 38 38 3) (.add 39 39 3)

def recBody : Stmt :=
  .seq (.load 33 27) <| .seq (.add 34 27 3) <| .seq (.load 35 34) <| .seq (.add 36 7 33) <|
  .seq (.store 36 35) <| .seq (.add 34 34 3) <| .seq (.load 37 34) <| .seq (.add 38 34 3) <|
  .seq (.const 39 0) <| .seq (.add 80 5 33) <| .seq (.whilelt 39 37 nbrBody) <|
  .seq (.copy 27 38) (.add 28 28 3)

/-- Push the forest edge whose two endpoints are at `R27`, `R27 + 1`, both ways. -/
def fedge : Stmt :=
  .seq (.load 33 27) <| .seq (.add 27 27 3) <| .seq (.load 34 27) <| .seq (.add 27 27 3) <|
  .seq (.add 80 6 33) <| .seq (.copy 81 34) <| .seq push <| .seq (.add 80 6 34) <|
  .seq (.copy 81 33) push

def fedgeBody : Stmt := .seq fedge (.add 28 28 3)

def parse1 : Stmt :=
  .seq (.add 27 1 3) <| .seq (.add 27 27 3) <| .seq (.load 24 27) <| .seq (.add 27 27 3) <|
  .seq (.load 26 27) <| .seq (.add 27 27 3) <| .seq (.load 25 27) <| .seq (.const 28 0) <|
  .seq (.whilelt 28 26 recBody) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.const 28 0) (.whilelt 28 26 fedgeBody)

def main1 : Stmt :=
  .seq setup <| .seq parse1 <| .seq (.const 26 0) <| .seq (.const 20 1) <| .seq core finish

def prog1 : Stmt := .seq relocate (.seq main1 writeOut)

/-! ### Part 2: the whole graph and a list of molecules -/

def gedgeBody : Stmt :=
  .seq (.load 33 27) <| .seq (.add 27 27 3) <| .seq (.load 34 27) <| .seq (.add 27 27 3) <|
  .seq (.add 80 5 33) <| .seq (.copy 81 34) <| .seq push <| .seq (.add 80 5 34) <|
  .seq (.copy 81 33) <| .seq push (.add 28 28 3)

def incr : Stmt := .seq (.load 36 35) <| .seq (.add 36 36 3) (.store 35 36)

def fdegBody : Stmt :=
  .seq fedge <| .seq (.add 35 7 33) <| .seq incr <| .seq (.add 35 7 34) <| .seq incr (.add 28 28 3)

def molBody : Stmt :=
  .seq (.load 33 92) <| .seq (.add 92 92 3) <| .seq (.load 25 92) <| .seq (.add 92 92 3) <|
  .seq (.load 34 92) <| .seq (.add 92 92 3) <|
  .seq (.ifle 33 19 (.add 26 34 3) (.const 26 0)) <| .seq (.add 20 90 3) <|
  .seq core (.add 90 90 3)

def parse2 : Stmt :=
  .seq (.add 27 1 3) <| .seq (.add 27 27 3) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.const 28 0) <| .seq (.whilelt 28 26 gedgeBody) <|
  .seq (.load 24 27) <| .seq (.add 27 27 3) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.const 28 0) <| .seq (.whilelt 28 26 fdegBody) <|
  .seq (.load 91 27) <| .seq (.add 92 27 3) (.const 90 0)

def main2 : Stmt :=
  .seq setup <| .seq parse2 <| .seq (.whilelt 90 91 molBody) finish

def prog2 : Stmt := .seq relocate (.seq main2 writeOut)

/-! ## Abstract objects and memory invariants -/

/-- A rooted tree on the node set `T`: parent codes `pr v = parent + 1`, depths `dep`. The root
may carry the code of a node outside `T`. -/
structure IsRooted (T : Finset ℕ) (r : ℕ) (pr dep : ℕ → ℕ) : Prop where
  root_mem : r ∈ T
  dep_root : dep r = 0
  pr_root : pr r = 0 ∨ ∃ b, b ∉ T ∧ pr r = b + 1
  par : ∀ v ∈ T, v ≠ r → ∃ p ∈ T, pr v = p + 1 ∧ dep v = dep p + 1

/-- `S` is connected in the tree: it has a top node, and every other node of `S` has its parent
in `S`. -/
def Conn (pr : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∃ t ∈ S, ∀ v ∈ S, v ≠ t → ∃ p ∈ S, pr v = p + 1

/-- `path x y` is the smallest connected set containing `x` and `y`. -/
structure IsPathFun (T : Finset ℕ) (pr : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ) : Prop where
  conn : ∀ x ∈ T, ∀ y ∈ T, Conn pr (path x y)
  left : ∀ x ∈ T, ∀ y ∈ T, x ∈ path x y
  right : ∀ x ∈ T, ∀ y ∈ T, y ∈ path x y
  sub : ∀ x ∈ T, ∀ y ∈ T, path x y ⊆ T
  min : ∀ S ⊆ T, Conn pr S → ∀ x ∈ S, ∀ y ∈ S, path x y ⊆ S

/-- The union of the regions meeting `P`, together with `P`. -/
def merged (Q : Finset (Finset ℕ)) (P : Finset ℕ) : Finset ℕ :=
  (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P

/-- One merge step. -/
def Step (adj : ℕ → List ℕ) (path : ℕ → ℕ → Finset ℕ) (Q Q' : Finset (Finset ℕ)) : Prop :=
  ∃ x y R₁ R₂, R₁ ∈ Q ∧ R₂ ∈ Q ∧ R₁ ≠ R₂ ∧ x ∈ R₁ ∧ y ∈ R₂ ∧ y ∈ adj x ∧
    Q' = insert (merged Q (path x y)) (Q.filter fun R => ¬ (R ∩ path x y).Nonempty)

/-- The initial regions: the slack nodes as singletons. -/
def init (T : Finset ℕ) (slk : ℕ → Prop) [DecidablePred slk] : Finset (Finset ℕ) :=
  (T.filter slk).image fun u => {u}

/-- A final state of the procedure. -/
def Outcome (adj : ℕ → List ℕ) (path : ℕ → ℕ → Finset ℕ) (Q₀ Q : Finset (Finset ℕ)) : Prop :=
  Relation.ReflTransGen (Step adj path) Q₀ Q ∧
    ∀ x y R₁ R₂, R₁ ∈ Q → R₂ ∈ Q → x ∈ R₁ → y ∈ R₂ → y ∈ adj x → R₁ = R₂

def cls (cov : Finset ℕ) (rep : ℕ → ℕ) (v : ℕ) : Finset ℕ := cov.filter fun u => rep u = rep v

def fam (cov : Finset ℕ) (rep : ℕ → ℕ) : Finset (Finset ℕ) := cov.image (cls cov rep)

structure UF (T : Finset ℕ) (pr : ℕ → ℕ) (cov : Finset ℕ) (up rep sz top : ℕ → ℕ) : Prop where
  sub : cov ⊆ T
  rep_cov : ∀ v ∈ cov, rep v ∈ cov
  up_cov : ∀ v ∈ cov, up v ∈ cov
  rep_up : ∀ v ∈ cov, rep (up v) = rep v
  root : ∀ v ∈ cov, up v = v → rep v = v
  up_rep : ∀ v ∈ cov, up (rep v) = rep v
  size_up : ∀ v ∈ cov, up v ≠ v → 2 * sz v ≤ sz (up v)
  sz_pos : ∀ v ∈ cov, 1 ≤ sz v
  sz_le : ∀ v ∈ cov, sz v ≤ T.card
  sz_root : ∀ v ∈ cov, up v = v → sz v = (cls cov rep v).card
  top_mem : ∀ v ∈ cov, up v = v → top v ∈ cls cov rep v
  top_par : ∀ v ∈ cov, up v = v → ∀ u ∈ cls cov rep v, u ≠ top v →
    ∃ p ∈ cls cov rep v, pr u = p + 1

/-- Number of union-find roots plus twice the number of uncovered nodes. -/
def pot (T cov : Finset ℕ) (up : ℕ → ℕ) : ℕ :=
  (cov.filter fun v => up v = v).card + 2 * (T.card - cov.card)

/-- The constant registers. -/
structure Const (n H0 k : ℕ) (σ : Regs) : Prop where
  r2 : σ 2 = (n : ℤ)
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r4 : σ 4 = (H0 : ℤ)
  r5 : σ 5 = (H0 : ℤ)
  r6 : σ 6 = ((H0 + n : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)
  r8 : σ 8 = ((H0 + 3 * n : ℕ) : ℤ)
  r9 : σ 9 = ((H0 + 4 * n : ℕ) : ℤ)
  r10 : σ 10 = ((H0 + 5 * n : ℕ) : ℤ)
  r11 : σ 11 = ((H0 + 6 * n : ℕ) : ℤ)
  r12 : σ 12 = ((H0 + 7 * n : ℕ) : ℤ)
  r13 : σ 13 = ((H0 + 8 * n : ℕ) : ℤ)
  r14 : σ 14 = ((H0 + 9 * n : ℕ) : ℤ)
  r15 : σ 15 = ((H0 + 10 * n : ℕ) : ℤ)
  r16 : σ 16 = ((H0 + 11 * n : ℕ) : ℤ)
  r17 : σ 17 = ((H0 + 12 * n : ℕ) : ℤ)
  r18 : σ 18 = ((H0 + 13 * n : ℕ) : ℤ)
  r19 : σ 19 = ((0 : ℕ) : ℤ)
  r24 : σ 24 = (k : ℤ)

/-- The fixed data of one molecule. -/
structure Inst (n H0 V : ℕ) (T : Finset ℕ) (r : ℕ) (pr dep : ℕ → ℕ) : Prop where
  base : 128 ≤ H0
  bound : H0 + 16 * n + 100 ≤ V
  sub : ∀ v ∈ T, v < n
  tree : IsRooted T r pr dep
  pr_le : ∀ v ∈ T, pr v ≤ n
  dep_le : ∀ v ∈ T, dep v ≤ n

/-- The memory holds the union-find state and the cover queue `qc`. -/
structure UMem (n H0 : ℕ) (T : Finset ℕ) (pr dep : ℕ → ℕ) (σ : Regs) (cov : Finset ℕ)
    (up sz top : ℕ → ℕ) (qc : List ℕ) : Prop where
  up_mem : ∀ v ∈ T, σ (H0 + 6 * n + v) = if v ∈ cov then ((up v + 1 : ℕ) : ℤ) else 0
  sz_mem : ∀ v ∈ cov, σ (H0 + 7 * n + v) = (sz v : ℤ)
  top_mem : ∀ v ∈ cov, up v = v → σ (H0 + 8 * n + v) = (top v : ℤ)
  par_mem : ∀ v ∈ T, σ (H0 + 4 * n + v) = (pr v : ℤ)
  dep_mem : ∀ v ∈ T, σ (H0 + 5 * n + v) = (dep v : ℤ)
  q_mem : ∀ i (h : i < qc.length), σ (H0 + 10 * n + i) = (qc[i] : ℤ)
  tail : σ 41 = (qc.length : ℤ)
  q_nodup : qc.Nodup
  q_set : ∀ v, v ∈ qc ↔ v ∈ cov

/-- Only registers `41 … 70`, the union-find cells of nodes of `T` and the cover queue change. -/
def UFrame (n H0 : ℕ) (T : Finset ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 41 ∨ 71 ≤ a) →
    (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
    (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → σ' a = σ a

/-- The cost bound of one `find`. -/
def fc (n : ℕ) : ℕ := 12 * (Nat.size n + 2)

/-- The cost of one iteration of the merge loop, and of the potential. -/
def mc (n : ℕ) : ℕ := 4 * fc n + 100

/-- A list in the heap `[lo, hi)`: a cell `a` holds an element and the address of the next cell;
the empty list is the address `0`. -/
def LList (σ : Regs) (lo hi : ℕ) : ℤ → List ℕ → Prop
  | p, [] => p = 0
  | p, w :: t => ∃ a : ℕ, p = (a : ℤ) ∧ lo ≤ a ∧ a + 2 ≤ hi ∧ σ a = (w : ℤ) ∧
      LList σ lo hi (σ (a + 1)) t

/-- The static memory of a molecule: adjacency lists of the graph and of the forest, and the
forest degrees. -/
structure Stat (n H0 k j lo hi : ℕ) (T : Finset ℕ) (adj fl : ℕ → List ℕ) (dF : ℕ → ℕ)
    (σ : Regs) : Prop where
  cn : Const n H0 k σ
  r20 : σ 20 = (j : ℤ)
  g : ∀ v ∈ T, LList σ lo hi (σ (H0 + v)) (adj v)
  f : ∀ v ∈ T, LList σ lo hi (σ (H0 + n + v)) (fl v)
  d : ∀ v ∈ T, σ (H0 + 2 * n + v) = (dF v : ℤ)

/-- Everything known about one molecule. -/
structure Mol (n H0 V k j lo hi : ℕ) (T : Finset ℕ) (r : ℕ) (pr dep : ℕ → ℕ)
    (adj fl : ℕ → List ℕ) (dF : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ) : Prop where
  inst : Inst n H0 V T r pr dep
  path : IsPathFun T pr path
  lo_le : H0 + 15 * n + 8 ≤ lo
  hi_le : hi ≤ V
  j_le : j ≤ V
  k_le : k ≤ V
  dF_le : ∀ v ∈ T, dF v ≤ V
  adj_lt : ∀ v ∈ T, ∀ w ∈ adj v, w < n
  adj_symm : ∀ v ∈ T, ∀ w ∈ T, w ∈ adj v → v ∈ adj w
  fl_nodup : ∀ v ∈ T, (fl v).Nodup
  fl_mem : ∀ v ∈ T, ∀ w, w ∈ fl v ↔ (w ∈ T ∧ pr w = v + 1) ∨ pr v = w + 1
  fl_lt : ∀ v ∈ T, ∀ w ∈ fl v, w < n

/-- The first `i` entries of `ql` are in the memory, together with their data. -/
structure QMem (n H0 j : ℕ) (pr dep : ℕ → ℕ) (T : Finset ℕ) (ql : List ℕ) (σ : Regs) : Prop where
  nodup : ql.Nodup
  sub : ∀ v ∈ ql, v ∈ T
  q : ∀ i (h : i < ql.length), σ (H0 + 9 * n + i) = (ql[i] : ℤ)
  cnt : σ 31 = (ql.length : ℤ)
  par : ∀ v ∈ ql, σ (H0 + 4 * n + v) = (pr v : ℤ)
  dp : ∀ v ∈ ql, σ (H0 + 5 * n + v) = (dep v : ℤ)
  st : ∀ v ∈ ql, σ (H0 + 3 * n + v) = (j : ℤ)

/-- Only registers `31 … 40`, the cells of nodes of `T` in the stamp, parent and depth arrays,
and the order array change. -/
def BFrame (n H0 : ℕ) (T : Finset ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 31 ∨ 41 ≤ a) →
    (∀ v ∈ T, a ≠ H0 + 3 * n + v ∧ a ≠ H0 + 4 * n + v ∧ a ≠ H0 + 5 * n + v) →
    (a < H0 + 9 * n ∨ H0 + 10 * n ≤ a) → σ' a = σ a

/-- Only the registers `22, 23, 27 … 89`, the cells of nodes of `T` in the per-node arrays, the
order and queue arrays, and `2·|T|` output cells from `wp` change. -/
def CFrame (n H0 : ℕ) (T : Finset ℕ) (wp : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ 90 ≤ a) →
    (∀ v ∈ T, a ≠ H0 + 3 * n + v ∧ a ≠ H0 + 4 * n + v ∧ a ≠ H0 + 5 * n + v ∧
      a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v ∧
      a ≠ H0 + 11 * n + v ∧ a ≠ H0 + 12 * n + v) →
    (a < H0 + 9 * n ∨ H0 + 11 * n ≤ a) → (a < wp ∨ wp + 2 * T.card ≤ a) → σ' a = σ a

/-- The encoding of a list of node lists: every list preceded by its length. -/
def enc (L : List (List ℕ)) : List ℕ := L.flatMap fun S => S.length :: S

/-- The cells from `a` hold the list `l`. -/
def Seg (σ : Regs) (a : ℕ) (l : List ℕ) : Prop := ∀ i (h : i < l.length), σ (a + i) = (l[i] : ℤ)

/-- The work for one molecule. -/
def wsum (T : Finset ℕ) (adj fl : ℕ → List ℕ) : ℕ :=
  ∑ v ∈ T, ((adj v).length + (fl v).length + 1)

/-- Add `w` at the front of the list of `x`. -/
def add1 (g : ℕ → List ℕ) (x w : ℕ) : ℕ → List ℕ := update g x (w :: g x)

/-- Add the edge `e` in both directions. -/
def addEdge (g : ℕ → List ℕ) (e : ℕ × ℕ) : ℕ → List ℕ := add1 (add1 g e.1 e.2) e.2 e.1

/-- The adjacency lists built from the edge list `es`. -/
def eadj (es : List (ℕ × ℕ)) : ℕ → List ℕ := es.foldl addEdge fun _ => []

/-- The cells of a list of edges. -/
def pairs (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

/-- The record of the node `v`. -/
def rec1 (dF : ℕ → ℕ) (nb : ℕ → List ℕ) (v : ℕ) : List ℕ := v :: dF v :: (nb v).length :: nb v

/-- The input `[n, k, |vs|]`, the records of the nodes of `vs`, `|fs|` and the pairs of `fs`. -/
def input1 (n k : ℕ) (vs : List ℕ) (dF : ℕ → ℕ) (nb : ℕ → List ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  [n, k, vs.length] ++ vs.flatMap (rec1 dF nb) ++ [fs.length] ++ pairs fs

/-- The hypotheses on the local data of a molecule. -/
structure Local (n k : ℕ) (vs : List ℕ) (r : ℕ) (pr dep dF : ℕ → ℕ) (nb : ℕ → List ℕ)
    (fs : List (ℕ × ℕ)) (path : ℕ → ℕ → Finset ℕ) : Prop where
  nodup : vs.Nodup
  head : ∃ tl, vs = r :: tl
  lt : ∀ v ∈ vs, v < n
  k_le : k ≤ n
  tree : IsRooted vs.toFinset r pr dep
  pr_root : pr r = 0
  pr_le : ∀ v ∈ vs, pr v ≤ n
  dep_le : ∀ v ∈ vs, dep v ≤ n
  path : IsPathFun vs.toFinset pr path
  dF_le : ∀ v ∈ vs, dF v ≤ n
  nb_lt : ∀ v ∈ vs, ∀ w ∈ nb v, w < n
  nb_symm : ∀ v ∈ vs, ∀ w ∈ vs, w ∈ nb v → v ∈ nb w
  fs_mem : ∀ e ∈ fs, e.1 ∈ vs ∧ e.2 ∈ vs
  fl_nodup : ∀ v ∈ vs, (eadj fs v).Nodup
  fl_mem : ∀ v ∈ vs, ∀ w, w ∈ eadj fs v ↔ (w ∈ vs ∧ pr w = v + 1) ∨ pr v = w + 1

/-- The size of the local data. -/
def lsize (vs : List ℕ) (nb : ℕ → List ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  (vs.map fun v => (nb v).length + 1).sum + fs.length

/-- The three cells of each molecule `(type, x, y)`. -/
def triples (ms : List (ℕ × ℕ × ℕ)) : List ℕ := ms.flatMap fun m => [m.1, m.2.1, m.2.2]

/-- The input `[n, |es|, es…, k, |fs|, fs…, |ms|, ms…]`. -/
def input2 (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (fs : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) :
    List ℕ :=
  [n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs ++ [ms.length] ++ triples ms

/-- What the program needs about one molecule `(t, x, y)`: its nodes `T`, rooted at `x`. -/
structure MolOK (n : ℕ) (fl : ℕ → List ℕ) (m : ℕ × ℕ × ℕ) (T : Finset ℕ) (pr dep : ℕ → ℕ)
    (path : ℕ → ℕ → Finset ℕ) : Prop where
  type_le : m.1 ≤ 1
  x_lt : m.2.1 < n
  y_lt : m.2.2 < n
  lt : ∀ v ∈ T, v < n
  tree : IsRooted T m.2.1 pr dep
  pr_root : pr m.2.1 = if m.1 = 0 then m.2.2 + 1 else 0
  pr_le : ∀ v ∈ T, pr v ≤ n
  dep_le : ∀ v ∈ T, dep v ≤ n
  path : IsPathFun T pr path
  fl_mem : ∀ v ∈ T, ∀ w, w ∈ fl v ↔ (w ∈ T ∧ pr w = v + 1) ∨ pr v = w + 1

/-- The regions `L` computed for one molecule. -/
def Regions (adj : ℕ → List ℕ) (path : ℕ → ℕ → Finset ℕ) (T : Finset ℕ) (slk : ℕ → Prop)
    [DecidablePred slk] (L : List (List ℕ)) : Prop :=
  (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
    Outcome adj path (init T slk) (L.map List.toFinset).toFinset ∧
    (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v ∈ T)

end MinDegST.Reg


