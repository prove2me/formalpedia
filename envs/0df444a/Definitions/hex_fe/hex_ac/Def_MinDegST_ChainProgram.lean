-- Prove2me | Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
-- name    : MinDegST_ChainProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T21:34:53.603633+00:00
-- url     : https://prove2.me/theorems/feac25f0-6488-55ab-b34a-1f3b9c761261
-- title:
--   Programs and data for extracting many augmenting chains
-- statement:
--   Definitions used to prove Lemma 16.1. It contains programs in the structured register-machine language `MinDegST.RAM.Stmt`: the chain-extraction program `chains` and its phases (adjacency lists, parsing of molecules and regions, search of the forest, reverse breadth-first search in the path-encoding graph, output of the chains), a clocked, bound-checked interpreter `sim` for machine code, and a driver `main` which calls two subroutines given as programs with an assumed specification `CallSpec`. It also defines the abstract instance data, certificates, invariants and frame predicates with which these phases are specified. It states no theorems.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); programs and abstract data for Lemma 16.1

import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt

/-! Programs and invariant definitions for Lemma 16.1: the reverse breadth-first search in the
path-encoding graph, the extraction of short augmenting chains, and the driver program. In the
chain part, nodes are the numbers `< n`; the search runs on *objects*: node `v` is object `v`,
region number `j` is object `n + j`. -/

set_option autoImplicit false

namespace MinDegST.Enc

open MinDegST.RAM Function

/-! ## Abstract data -/

def addEdge (g : ℕ → List ℕ) (a b : ℕ) : ℕ → List ℕ :=
  update (update g a (b :: g a)) b (a :: update g a (b :: g a) b)

def nbrFrom (g : ℕ → List ℕ) (es : List (ℕ × ℕ)) : ℕ → List ℕ :=
  es.foldl (fun g e => addEdge g e.1 e.2) g

/-- Adjacency lists of an edge list, in the order the program builds them. -/
def nbr (es : List (ℕ × ℕ)) : ℕ → List ℕ := nbrFrom (fun _ => []) es

def pairs (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

def famEnc (rg : List (List ℕ)) : List ℕ := rg.length :: rg.flatMap fun S => S.length :: S

def triples (ms : List (ℕ × ℕ × ℕ)) : List ℕ := ms.flatMap fun m => [m.1, m.2.1, m.2.2]

/-- The instance. A molecule is `(tag, x, y)`: tag `0` for the normal molecule of the edge `(x,y)`,
tag `1` for the special molecule with root `x`. -/
structure Data where
  n : ℕ
  k : ℕ
  es : List (ℕ × ℕ)
  fs : List (ℕ × ℕ)
  ms : List (ℕ × ℕ × ℕ)
  rg : List (List ℕ)

def Data.deg (D : Data) (v : ℕ) : ℕ := (nbr D.fs v).length

/-- The parent code of the source node of a molecule. -/
def srcCode (m : ℕ × ℕ × ℕ) : ℕ := if m.1 = 0 then m.2.2 + 2 else 1

/-- `reg v = j + 1` iff `v` lies in region `j`, and `0` if it lies in none. -/
structure RegCode (rg : List (List ℕ)) (reg : ℕ → ℕ) : Prop where
  of_mem : ∀ j (h : j < rg.length), ∀ v ∈ rg[j], reg v = j + 1
  to_mem : ∀ v, reg v ≠ 0 → ∃ j, ∃ h : j < rg.length, reg v = j + 1 ∧ v ∈ rg[j]

/-- Region `j` contains the root of a special molecule. -/
def IsEntry (D : Data) (j : ℕ) : Prop :=
  ∃ h : j < D.rg.length, ∃ m ∈ D.ms, m.1 ≠ 0 ∧ m.2.1 ∈ D.rg[j]

/-- Parent codes computed by the multi-source search of the forest: `0` unvisited, `1` visited
without parent, `p + 2` parent `p`. -/
structure ParCert (n : ℕ) (fs : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (pc : ℕ → ℕ)
    (po : List ℕ) : Prop where
  nodup : po.Nodup
  lt : ∀ v ∈ po, v < n
  mem : ∀ v < n, v ∈ po ↔ pc v ≠ 0
  src : ∀ m ∈ ms, m.2.1 ∈ po ∧ pc m.2.1 = srcCode m
  other : ∀ i (h : i < po.length), (∀ m ∈ ms, m.2.1 ≠ po[i]) →
    ∃ j, ∃ hj : j < po.length, j < i ∧ po[i] ∈ nbr fs po[j] ∧ po[i] + 2 ≠ pc po[j] ∧
      pc po[i] = po[j] + 2
  closed : ∀ v ∈ po, ∀ w ∈ nbr fs v, w + 2 ≠ pc v → pc w ≠ 0

def obj (n : ℕ) (reg : ℕ → ℕ) (c : ℕ) : ℕ := if reg c = 0 then c else n + reg c - 1

/-- An edge `(w, z)` which puts the region of `w` at distance two from the sink. -/
def Term (D : Data) (reg : ℕ → ℕ) (w z : ℕ) : Prop :=
  reg w ≠ 0 ∧ reg z ≠ reg w ∧ (D.deg z ≤ D.k ∨ reg z ≠ 0)

/-- The arrays computed by the search. -/
structure Tab where
  dist : ℕ → ℕ
  down : ℕ → ℕ
  ew : ℕ → ℕ
  ez : ℕ → ℕ

/-- The certificate of the reverse breadth-first search. -/
structure Cert (D : Data) (reg pc : ℕ → ℕ) (T : Tab) (ord : List ℕ) : Prop where
  nodup : ord.Nodup
  lt : ∀ o ∈ ord, o < D.n + D.rg.length
  mem : ∀ o < D.n + D.rg.length, o ∈ ord ↔ T.dist o ≠ 0
  sorted : ord.Pairwise (fun a b => T.dist a ≤ T.dist b)
  dle : ∀ o ∈ ord, T.dist o ≤ ord.length + 1
  two : ∀ o ∈ ord, 2 ≤ T.dist o
  snd_reg : ∀ j (h : j < D.rg.length), D.n + j ∈ ord →
    T.ew j ∈ D.rg[j] ∧ T.ez j ∈ nbr D.es (T.ew j) ∧
      ((T.dist (D.n + j) = 2 ∧ Term D reg (T.ew j) (T.ez j)) ∨
        (reg (T.ez j) = 0 ∧ T.ez j ∈ ord ∧ T.dist (D.n + j) = T.dist (T.ez j) + 1 ∧
          3 ≤ T.dist (D.n + j)))
  snd_node : ∀ v < D.n, v ∈ ord → reg v = 0 ∧ T.down v < D.n ∧ pc (T.down v) = v + 2 ∧
    obj D.n reg (T.down v) ∈ ord ∧ T.dist v = T.dist (obj D.n reg (T.down v)) + 1
  c_term : ∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z →
    T.dist (D.n + reg w - 1) ≠ 0 ∧ T.dist (D.n + reg w - 1) ≤ 2
  c_par : ∀ c < D.n, ∀ X < D.n, pc c = X + 2 → reg X = 0 → T.dist (obj D.n reg c) ≠ 0 →
    T.dist X ≠ 0 ∧ T.dist X ≤ T.dist (obj D.n reg c) + 1
  c_nbr : ∀ c < D.n, reg c = 0 → T.dist c ≠ 0 → ∀ w ∈ nbr D.es c, reg w ≠ 0 →
    T.dist (D.n + reg w - 1) ≠ 0 ∧ T.dist (D.n + reg w - 1) ≤ T.dist c + 1

/-- The transition edges along the search path from object `o`. -/
def walk (D : Data) (reg : ℕ → ℕ) (T : Tab) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | f + 1, o =>
    if D.n ≤ o then
      (T.ew (o - D.n), T.ez (o - D.n)) ::
        (if T.dist o ≤ 2 then [] else walk D reg T f (T.ez (o - D.n)))
    else walk D reg T f (obj D.n reg (T.down o))

def chainOf (D : Data) (reg : ℕ → ℕ) (T : Tab) (o : ℕ) : List (ℕ × ℕ) :=
  walk D reg T (T.dist o) o

/-- Keep the entries while the running sum of distances stays within `B`. -/
def sel (B : ℕ) (dist : ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | tot, o :: l =>
    if tot + dist o ≤ B then o :: sel B dist (tot + dist o) l else sel B dist (tot + dist o) l

def entries (n : ℕ) (ent : ℕ → ℕ) (ord : List ℕ) : List ℕ :=
  ord.filter fun o => decide (n ≤ o ∧ ent (o - n) = 1)

def chainCode (c : List (ℕ × ℕ)) : List ℕ := c.length :: c.map Prod.fst ++ c.map Prod.snd

def chainsOut (D : Data) (reg ent : ℕ → ℕ) (T : Tab) (ord : List ℕ) : List ℕ :=
  let s := sel (12 * D.n) T.dist 0 (entries D.n ent ord)
  s.length :: s.flatMap fun o => chainCode (chainOf D reg T o)

/-! ## Memory predicates -/

/-- The cells from `a` on hold the list `l`. -/
def Seg (σ : Regs) (a : ℕ) (l : List ℕ) : Prop := ∀ i (h : i < l.length), σ (a + i) = (l[i] : ℤ)

/-- The array of length `len` at `a` holds `f`. -/
def Arr (σ : Regs) (a len : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < len, σ (a + i) = (f i : ℤ)

/-- A linked list with cells `(value, next)` in `[lo, free)`. -/
def LL (σ : Regs) (lo free : ℕ) : ℕ → List ℕ → Prop
  | p, [] => p = 0
  | p, v :: l => lo ≤ p ∧ p + 2 ≤ free ∧ σ p = (v : ℤ) ∧
      ∃ nx : ℕ, σ (p + 1) = (nx : ℤ) ∧ LL σ lo free nx l

/-- All the lists `g v`, `v < n`, with heads at `h + v`. -/
def Lists (σ : Regs) (h n lo free : ℕ) (g : ℕ → List ℕ) : Prop :=
  ∀ v < n, ∃ p : ℕ, σ (h + v) = (p : ℤ) ∧ LL σ lo free p (g v)

/-! ## Constant registers and array addresses -/

/-- Registers `10 … 16` hold constants, `20 … 33` the array addresses. -/
structure Regs0 (n k m H : ℕ) (σ : Regs) : Prop where
  r10 : σ 10 = ((1 : ℕ) : ℤ)
  r11 : σ 11 = ((0 : ℕ) : ℤ)
  r12 : σ 12 = ((2 : ℕ) : ℤ)
  r13 : σ 13 = (n : ℤ)
  r14 : σ 14 = (k : ℤ)
  r15 : σ 15 = ((12 * n : ℕ) : ℤ)
  r16 : σ 16 = (m : ℤ)
  r20 : σ 20 = (H : ℤ)
  r21 : σ 21 = ((H + n : ℕ) : ℤ)
  r22 : σ 22 = ((H + 2 * n : ℕ) : ℤ)
  r23 : σ 23 = ((H + 3 * n : ℕ) : ℤ)
  r24 : σ 24 = ((H + 4 * n : ℕ) : ℤ)
  r25 : σ 25 = ((H + 5 * n : ℕ) : ℤ)
  r26 : σ 26 = ((H + 6 * n : ℕ) : ℤ)
  r27 : σ 27 = ((H + 7 * n : ℕ) : ℤ)
  r28 : σ 28 = ((H + 8 * n : ℕ) : ℤ)
  r29 : σ 29 = ((H + 9 * n : ℕ) : ℤ)
  r30 : σ 30 = ((H + 10 * n : ℕ) : ℤ)
  r31 : σ 31 = ((H + 11 * n : ℕ) : ℤ)
  r32 : σ 32 = ((H + 13 * n : ℕ) : ℤ)
  r33 : σ 33 = ((H + 15 * n : ℕ) : ℤ)

/-! ## The programs -/

/-- Push the value `R41` onto the list whose head cell is `R40`; `R34` is the free pointer. -/
def push : Stmt :=
  .seq (.store 34 41) <| .seq (.add 42 34 10) <| .seq (.load 43 40) <| .seq (.store 42 43) <|
  .seq (.store 40 34) (.add 34 42 10)

def incr (d : ℕ) (x : ℕ) : Stmt :=
  .seq (.add 54 d x) <| .seq (.load 55 54) <| .seq (.add 55 55 10) (.store 54 55)

def buildBody (h d : ℕ) : Stmt :=
  .seq (.load 52 50) <| .seq (.add 50 50 10) <| .seq (.load 53 50) <| .seq (.add 50 50 10) <|
  .seq (.add 40 h 52) <| .seq (.copy 41 53) <| .seq push <| .seq (.add 40 h 53) <|
  .seq (.copy 41 52) <| .seq push <| .seq (incr d 52) <| .seq (incr d 53) (.add 51 51 10)

/-- Adjacency lists (heads at `R[h]`) and degrees (at `R[d]`) of the `R[c]` pairs starting at
address `R[p]`. -/
def build (h d p c : ℕ) : Stmt :=
  .seq (.copy 50 p) <| .seq (.const 51 0) (.whilelt 51 c (buildBody h d))

def memberBody : Stmt :=
  .seq (.load 67 61) <| .seq (.add 68 21 67) <| .seq (.store 68 66) <| .seq (.add 61 61 10)
  (.add 65 65 10)

def regionBody : Stmt :=
  .seq (.add 63 25 62) <| .seq (.store 63 61) <| .seq (.load 64 61) <| .seq (.add 61 61 10) <|
  .seq (.const 65 0) <| .seq (.add 66 62 10) <| .seq (.whilelt 65 64 memberBody) (.add 62 62 10)

/-- Region codes and start addresses from the family at address `R36`. -/
def regions : Stmt :=
  .seq (.load 60 36) <| .seq (.add 61 36 10) <| .seq (.const 62 0) (.whilelt 62 60 regionBody)

def specialMol : Stmt :=
  .seq (.store 66 10) <| .seq (.add 68 21 64) <| .seq (.load 68 68) <|
  .ifle 68 11 .skip (.seq (.add 71 24 68) <| .seq (.sub 71 71 10) (.store 71 10))

def molBody : Stmt :=
  .seq (.load 63 61) <| .seq (.add 61 61 10) <| .seq (.load 64 61) <| .seq (.add 61 61 10) <|
  .seq (.load 65 61) <| .seq (.add 61 61 10) <| .seq (.add 66 22 64) <|
  .seq (.ifle 63 11 (.seq (.add 67 65 12) (.store 66 67)) specialMol) <|
  .seq (.add 67 23 70) <| .seq (.store 67 64) <| .seq (.add 70 70 10) (.add 62 62 10)

/-- Source codes, entry flags and the initial queue (tail `R70`) from the molecules at `R35`. -/
def mols : Stmt :=
  .seq (.load 60 35) <| .seq (.add 61 35 10) <| .seq (.const 62 0) <| .seq (.const 70 0)
  (.whilelt 62 60 molBody)

def parVisit : Stmt :=
  .seq (.add 81 22 79) <| .seq (.load 82 81) <|
  .ifle 82 11 (.seq (.add 83 74 12) <| .seq (.store 81 83) <| .seq (.add 84 23 70) <|
    .seq (.store 84 79) (.add 70 70 10)) .skip

def parNb : Stmt :=
  .seq (.load 79 78) <| .seq (.add 80 79 12) <|
  .seq (.ifle 80 76 (.ifle 76 80 .skip parVisit) parVisit) <|
  .seq (.add 85 78 10) (.load 78 85)

def parNode : Stmt :=
  .seq (.add 73 23 72) <| .seq (.load 74 73) <| .seq (.add 75 22 74) <| .seq (.load 76 75) <|
  .seq (.add 77 27 74) <| .seq (.load 78 77) <| .seq (.whilelt 11 78 parNb) (.add 72 72 10)

def parBfs : Stmt := .seq (.const 72 0) (.whilelt 72 70 parNode)

def termAct : Stmt :=
  .seq (.add 92 31 13) <| .seq (.add 92 92 88) <| .seq (.sub 92 92 10) <| .seq (.load 93 92) <|
  .ifle 93 11
    (.seq (.store 92 12) <| .seq (.sub 94 88 10) <| .seq (.add 95 28 94) <| .seq (.store 95 86) <|
      .seq (.add 95 29 94) <| .seq (.store 95 87) <| .seq (.add 96 13 94) <|
      .seq (.add 97 32 90) <| .seq (.store 97 96) (.add 90 90 10))
    .skip

def termCheck : Stmt :=
  .ifle 89 11 (.seq (.add 91 20 87) <| .seq (.load 91 91) (.ifle 91 14 termAct .skip)) termAct

/-- Is `(R86, R87)` a terminal edge? -/
def term : Stmt :=
  .seq (.add 88 21 86) <| .seq (.load 88 88) <|
  .ifle 88 11 .skip
    (.seq (.add 89 21 87) <| .seq (.load 89 89) <|
      .ifle 89 88 (.ifle 88 89 .skip termCheck) termCheck)

def scanBody : Stmt :=
  .seq (.load 52 50) <| .seq (.add 50 50 10) <| .seq (.load 53 50) <| .seq (.add 50 50 10) <|
  .seq (.copy 86 52) <| .seq (.copy 87 53) <| .seq term <| .seq (.copy 86 53) <|
  .seq (.copy 87 52) <| .seq term (.add 51 51 10)

/-- The initial queue (tail `R90`) of the main search: the terminal regions. -/
def scan : Stmt :=
  .seq (.const 90 0) <| .seq (.copy 50 17) <| .seq (.const 51 0) (.whilelt 51 16 scanBody)

def updNew : Stmt :=
  .seq (.store 85 76) <| .seq (.add 87 30 83) <| .seq (.store 87 79) <| .seq (.add 88 32 90) <|
  .seq (.store 88 83) (.add 90 90 10)

/-- Relax the parent of the node `R79` at distance `R76`. -/
def upd : Stmt :=
  .seq (.add 81 22 79) <| .seq (.load 82 81) <|
  .ifle 12 82
    (.seq (.sub 83 82 12) <| .seq (.add 84 21 83) <| .seq (.load 84 84) <|
      .ifle 84 11
        (.seq (.add 85 31 83) <| .seq (.load 86 85) <| .ifle 86 11 updNew .skip)
        .skip)
    .skip

def nbNew : Stmt :=
  .seq (.store 95 76) <| .seq (.sub 97 94 10) <| .seq (.add 98 28 97) <| .seq (.store 98 93) <|
  .seq (.add 98 29 97) <| .seq (.store 98 74) <| .seq (.add 99 13 97) <| .seq (.add 98 32 90) <|
  .seq (.store 98 99) (.add 90 90 10)

def nbBody : Stmt :=
  .seq (.load 93 92) <| .seq (.add 94 21 93) <| .seq (.load 94 94) <|
  .seq (.ifle 94 11 .skip
    (.seq (.add 95 31 13) <| .seq (.add 95 95 94) <| .seq (.sub 95 95 10) <| .seq (.load 96 95) <|
      .ifle 96 11 nbNew .skip)) <|
  .seq (.add 93 92 10) (.load 92 93)

def nodeCase : Stmt :=
  .seq (.copy 79 74) <| .seq upd <| .seq (.add 91 26 74) <| .seq (.load 92 91)
  (.whilelt 11 92 nbBody)

def regBody : Stmt :=
  .seq (.load 79 92) <| .seq upd <| .seq (.add 92 92 10) (.add 94 94 10)

def regCase : Stmt :=
  .seq (.sub 91 74 13) <| .seq (.add 92 25 91) <| .seq (.load 92 92) <| .seq (.load 93 92) <|
  .seq (.add 92 92 10) <| .seq (.const 94 0) (.whilelt 94 93 regBody)

def mainNode : Stmt :=
  .seq (.add 73 32 72) <| .seq (.load 74 73) <| .seq (.add 75 31 74) <| .seq (.load 76 75) <|
  .seq (.add 76 76 10) <| .seq (.ifle 13 74 regCase nodeCase) (.add 72 72 10)

def mainBfs : Stmt := .seq (.const 72 0) (.whilelt 72 90 mainNode)

def walkNode : Stmt :=
  .seq (.add 74 30 70) <| .seq (.load 74 74) <| .seq (.add 75 21 74) <| .seq (.load 75 75) <|
  .ifle 75 11 (.copy 70 74) (.seq (.add 70 13 75) (.sub 70 70 10))

def walkReg : Stmt :=
  .seq (.sub 76 70 13) <| .seq (.add 77 28 76) <| .seq (.load 77 77) <| .seq (.store 61 77) <|
  .seq (.add 61 61 10) <| .seq (.add 78 29 76) <| .seq (.load 78 78) <| .seq (.add 79 33 72) <|
  .seq (.store 79 78) <| .seq (.add 72 72 10) <| .seq (.add 80 31 70) <| .seq (.load 80 80) <|
  .ifle 80 12 (.const 73 1) (.copy 70 78)

def walkBody : Stmt := .ifle 13 70 walkReg walkNode

def copyTmp : Stmt :=
  .seq (.add 82 33 81) <| .seq (.load 82 82) <| .seq (.store 61 82) <| .seq (.add 61 61 10)
  (.add 81 81 10)

/-- Write the chain of the entry object `R65` at `R61`. -/
def emitChain : Stmt :=
  .seq (.copy 70 65) <| .seq (.copy 71 61) <| .seq (.add 61 61 10) <| .seq (.const 72 0) <|
  .seq (.const 73 0) <| .seq (.whilelt 73 10 walkBody) <| .seq (.store 71 72) <|
  .seq (.const 81 0) <| .seq (.whilelt 81 72 copyTmp) (.add 60 60 10)

def emitEntry : Stmt :=
  .seq (.add 68 31 65) <| .seq (.load 68 68) <| .seq (.add 62 62 68) (.ifle 62 15 emitChain .skip)

def emitBody : Stmt :=
  .seq (.add 64 32 63) <| .seq (.load 65 64) <|
  .seq (.ifle 13 65
    (.seq (.sub 66 65 13) <| .seq (.add 67 24 66) <| .seq (.load 67 67) <|
      .ifle 10 67 emitEntry .skip)
    .skip) (.add 63 63 10)

/-- Write the number of chains at `R37` and the chains after it; `R61` ends past the last one. -/
def emit : Stmt :=
  .seq (.const 60 0) <| .seq (.add 61 37 10) <| .seq (.const 62 0) <| .seq (.const 63 0) <|
  .seq (.whilelt 63 90 emitBody) (.store 37 60)

/-! ## Interface of the whole program -/

structure CWf (D : Data) : Prop where
  n1 : 1 ≤ D.n
  es : ∀ e ∈ D.es, e.1 < D.n ∧ e.2 < D.n
  fs : ∀ e ∈ D.fs, e.1 < D.n ∧ e.2 < D.n
  fsn : D.fs.length ≤ D.n
  ms : ∀ m ∈ D.ms, m.2.1 < D.n ∧ m.2.2 < D.n
  msnd : (D.ms.map fun m => m.2.1).Nodup
  mslen : D.ms.length ≤ D.n
  rgl : ∀ S ∈ D.rg, ∀ v ∈ S, v < D.n
  rgd : ∀ i j (hi : i < D.rg.length) (hj : j < D.rg.length) v, v ∈ D.rg[i] → v ∈ D.rg[j] → i = j
  rgq : D.rg.length ≤ D.n
  rgs : (D.rg.map List.length).sum ≤ D.n

/-- What the search tables certify. -/
structure COut (D : Data) (reg pc ent : ℕ → ℕ) (po : List ℕ) (T : Tab) (ord : List ℕ) :
    Prop where
  code : RegCode D.rg reg
  par : ParCert D.n D.fs D.ms pc po
  ent : ∀ j < D.rg.length, (ent j = 1 ↔ IsEntry D j)
  cert : Cert D reg pc T ord

/-! ## Invariants and frames of the phases -/

/-- What `build` leaves unchanged. -/
def BFrame (hd n dg free : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 34 → (a < 40 ∨ 100 ≤ a) → (a < hd ∨ hd + n ≤ a) → (a < dg ∨ dg + n ≤ a) → a < free →
    σ' a = σ a

/-- Offset of the length cell of region `j` in the encoded family. -/
def off (rg : List (List ℕ)) (j : ℕ) : ℕ := 1 + ((rg.take j).flatMap fun S => S.length :: S).length

structure MInv (n H : ℕ) (ms : List (ℕ × ℕ × ℕ)) (reg : ℕ → ℕ) (σ0 : Regs) (i : ℕ)
    (pc ent : ℕ → ℕ) (σ : Regs) : Prop where
  par : Arr σ (H + 2 * n) n pc
  pc1 : ∀ m ∈ ms.take i, pc m.2.1 = srcCode m
  pc0 : ∀ v, (∀ m ∈ ms.take i, m.2.1 ≠ v) → pc v = 0
  enta : Arr σ (H + 4 * n) n ent
  ent01 : ∀ j, ent j = 0 ∨ ent j = 1
  ent1 : ∀ j, ent j = 1 ↔ ∃ m ∈ ms.take i, m.1 ≠ 0 ∧ reg m.2.1 = j + 1
  q : ∀ l (h : l < ms.length), l < i → σ (H + 3 * n + l) = ((ms[l]).2.1 : ℤ)
  r70 : σ 70 = (i : ℤ)
  frame : ∀ a, (a < 60 ∨ 72 ≤ a) → (a < H + 2 * n ∨ H + 5 * n ≤ a) → σ a = σ0 a

/-- The queue invariant: everything of `ParCert` except closedness. -/
structure PQ (n H : ℕ) (fs : List (ℕ × ℕ)) (ms : List (ℕ × ℕ × ℕ)) (pc : ℕ → ℕ) (po : List ℕ)
    (σ : Regs) : Prop where
  nodup : po.Nodup
  lt : ∀ v ∈ po, v < n
  mem : ∀ v < n, v ∈ po ↔ pc v ≠ 0
  le : ∀ v, pc v ≤ n + 2
  src : ∀ m ∈ ms, m.2.1 ∈ po ∧ pc m.2.1 = srcCode m
  other : ∀ i (h : i < po.length), (∀ m ∈ ms, m.2.1 ≠ po[i]) →
    ∃ j, ∃ hj : j < po.length, j < i ∧ po[i] ∈ nbr fs po[j] ∧ po[i] + 2 ≠ pc po[j] ∧
      pc po[i] = po[j] + 2
  par : Arr σ (H + 2 * n) n pc
  q : ∀ i (h : i < po.length), σ (H + 3 * n + i) = (po[i] : ℤ)
  r70 : σ 70 = (po.length : ℤ)

def PFrame (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 70 ∨ 86 ≤ a) → (a < H + 2 * n ∨ H + 4 * n ≤ a) → σ' a = σ a

structure PIn (n H lo free : ℕ) (fs : List (ℕ × ℕ)) (σ0 σ : Regs) : Prop where
  r10 : σ0 10 = ((1 : ℕ) : ℤ)
  r11 : σ0 11 = ((0 : ℕ) : ℤ)
  r12 : σ0 12 = ((2 : ℕ) : ℤ)
  r22 : σ0 22 = ((H + 2 * n : ℕ) : ℤ)
  r23 : σ0 23 = ((H + 3 * n : ℕ) : ℤ)
  r27 : σ0 27 = ((H + 7 * n : ℕ) : ℤ)
  lists : Lists σ0 (H + 7 * n) n lo free (nbr fs)
  frame : PFrame n H σ0 σ

/-- Static facts on the instance. -/
structure Good (D : Data) (reg pc : ℕ → ℕ) : Prop where
  n1 : 1 ≤ D.n
  qn : D.rg.length ≤ D.n
  eslt : ∀ e ∈ D.es, e.1 < D.n ∧ e.2 < D.n
  rgl : ∀ S ∈ D.rg, ∀ v ∈ S, v < D.n
  rgs : (D.rg.map List.length).sum ≤ D.n
  code : RegCode D.rg reg
  parlt : ∀ c X, pc c = X + 2 → X < D.n
  pcle : ∀ c, pc c ≤ D.n + 2
  degle : ∀ v, D.deg v ≤ 2 * D.fs.length

/-- The memory read by the search. -/
structure Stat (D : Data) (reg pc : ℕ → ℕ) (H lo free : ℕ) (σ : Regs) : Prop where
  c : Regs0 D.n D.k D.es.length H σ
  deg : Arr σ H D.n D.deg
  reg : Arr σ (H + D.n) D.n reg
  par : Arr σ (H + 2 * D.n) D.n pc
  rs : ∀ j (h : j < D.rg.length), ∃ a : ℕ, σ (H + 5 * D.n + j) = (a : ℤ) ∧
    Seg σ a ((D.rg[j]).length :: D.rg[j]) ∧ 100 ≤ a ∧ a + (D.rg[j]).length + 1 ≤ H
  lists : Lists σ (H + 6 * D.n) D.n lo free (nbr D.es)

structure Layout (D : Data) (H lo free V : ℕ) : Prop where
  hH : 100 ≤ H
  hlo : H + 18 * D.n ≤ lo
  hlf : lo ≤ free
  hV : H + 20 * D.n + free + 2 * D.es.length + 2 * D.fs.length + D.k + 10 ≤ V

def SFrame (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 50 ∨ 100 ≤ a) → (a < H + 8 * n ∨ H + 15 * n ≤ a) → σ' a = σ a

/-- The queue of the search and the arrays it writes. -/
structure BQ (D : Data) (reg pc : ℕ → ℕ) (H : ℕ) (T : Tab) (ord : List ℕ) (σ : Regs) : Prop where
  nodup : ord.Nodup
  lt : ∀ o ∈ ord, o < D.n + D.rg.length
  mem : ∀ o < D.n + D.rg.length, o ∈ ord ↔ T.dist o ≠ 0
  sorted : ord.Pairwise (fun a b => T.dist a ≤ T.dist b)
  dle : ∀ i (h : i < ord.length), T.dist ord[i] ≤ i + 2
  two : ∀ o ∈ ord, 2 ≤ T.dist o
  snd_reg : ∀ j (h : j < D.rg.length), D.n + j ∈ ord →
    T.ew j ∈ D.rg[j] ∧ T.ez j ∈ nbr D.es (T.ew j) ∧
      ((T.dist (D.n + j) = 2 ∧ Term D reg (T.ew j) (T.ez j)) ∨
        (reg (T.ez j) = 0 ∧ T.ez j ∈ ord ∧ T.dist (D.n + j) = T.dist (T.ez j) + 1 ∧
          3 ≤ T.dist (D.n + j)))
  snd_node : ∀ v < D.n, v ∈ ord → reg v = 0 ∧ T.down v < D.n ∧ pc (T.down v) = v + 2 ∧
    obj D.n reg (T.down v) ∈ ord ∧ T.dist v = T.dist (obj D.n reg (T.down v)) + 1
  dist : Arr σ (H + 11 * D.n) (D.n + D.rg.length) T.dist
  down : Arr σ (H + 10 * D.n) D.n T.down
  ew : Arr σ (H + 8 * D.n) D.rg.length T.ew
  ez : Arr σ (H + 9 * D.n) D.rg.length T.ez
  q : ∀ i (h : i < ord.length), σ (H + 13 * D.n + i) = (ord[i] : ℤ)
  r90 : σ 90 = (ord.length : ℤ)

/-- Distances once set stay. -/
def Mono (T T' : Tab) : Prop := ∀ o, T.dist o ≠ 0 → T'.dist o = T.dist o

/-- The state of the queue during the scan. -/
def Two (D : Data) (T : Tab) (ord : List ℕ) : Prop := (∀ o ∈ ord, T.dist o = 2) ∧
  (∀ v < D.n, v ∉ ord)

/-- What `upd` and the neighbour loop may change. -/
def UFr (n H : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 90 → (a < 81 ∨ 89 ≤ a) → (a < H + 8 * n ∨ H + 15 * n ≤ a) → σ' a = σ a

structure EPre (D : Data) (reg ent : ℕ → ℕ) (T : Tab) (ord : List ℕ) (H O : ℕ) (σ : Regs) :
    Prop where
  c : Regs0 D.n D.k D.es.length H σ
  regA : Arr σ (H + D.n) D.n reg
  entA : Arr σ (H + 4 * D.n) D.rg.length ent
  ent01 : ∀ j, ent j = 0 ∨ ent j = 1
  dist : Arr σ (H + 11 * D.n) (D.n + D.rg.length) T.dist
  down : Arr σ (H + 10 * D.n) D.n T.down
  ew : Arr σ (H + 8 * D.n) D.rg.length T.ew
  ez : Arr σ (H + 9 * D.n) D.rg.length T.ez
  q : ∀ i (h : i < ord.length), σ (H + 13 * D.n + i) = (ord[i] : ℤ)
  r37 : σ 37 = (O : ℤ)

structure ELay (D : Data) (H O V : ℕ) : Prop where
  hH : 100 ≤ H
  hO : H + 18 * D.n ≤ O
  hV : H + O + 60 * D.n + D.es.length + 10 ≤ V
  hV2 : 8 * D.n * D.n + 40 * D.n ≤ V

/-- What `emit` and its parts may change. -/
def EFr (D : Data) (H O : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 60 ∨ 84 ≤ a) → (a < H + 15 * D.n ∨ H + 18 * D.n ≤ a) →
    (a < O ∨ O + 36 * D.n + 1 ≤ a) → σ' a = σ a

def flat (D : Data) (reg : ℕ → ℕ) (T : Tab) (l : List ℕ) : List ℕ :=
  l.flatMap fun o => chainCode (chainOf D reg T o)

/-- The whole chain-extraction program. `R17`/`R16`: input graph pairs and their number,
`R18`/`R19`: forest pairs and their number, `R34`: free memory, `R35`: molecules, `R36`: region
family, `R37`: output address. -/
def chains : Stmt :=
  .seq (build 26 33 17 16) <| .seq (build 27 20 18 19) <| .seq regions <| .seq mols <|
  .seq parBfs <| .seq scan <| .seq mainBfs emit

/-- Static data of an instance and the places of its inputs. -/
structure CIn (D : Data) (H V O aE aF aM aR : ℕ) (σ : Regs) : Prop where
  c : Regs0 D.n D.k D.es.length H σ
  r17 : σ 17 = (aE : ℤ)
  r18 : σ 18 = (aF : ℤ)
  r19 : σ 19 = (D.fs.length : ℤ)
  r34 : σ 34 = ((H + 18 * D.n : ℕ) : ℤ)
  r35 : σ 35 = (aM : ℤ)
  r36 : σ 36 = (aR : ℤ)
  r37 : σ 37 = (O : ℤ)
  es : Seg σ aE (pairs D.es)
  fs : Seg σ aF (pairs D.fs)
  ms : Seg σ aM (D.ms.length :: triples D.ms)
  rg : Seg σ aR (famEnc D.rg)
  bE : 100 ≤ aE ∧ aE + 2 * D.es.length ≤ H
  bF : 100 ≤ aF ∧ aF + 2 * D.fs.length ≤ H
  bM : 100 ≤ aM ∧ aM + 3 * D.ms.length + 1 ≤ H
  bR : 100 ≤ aR ∧ aR + (famEnc D.rg).length ≤ H
  zero : ∀ a, H ≤ a → a < H + 18 * D.n → σ a = 0
  hO : H + 18 * D.n ≤ O
  hV : H + O + 100 * D.n + 20 * D.es.length + 20 * D.fs.length + D.k + 100 ≤ V
  hV2 : 8 * D.n * D.n + 40 * D.n ≤ V

end MinDegST.Enc

/-! ## A clocked, bound-checked interpreter for straight-line machine code

The statement `sim R P` interprets the instruction list `P` on a block of memory. -/

namespace MinDegST.Sim

open MinDegST.RAM Function

/-- Instructions of the emulated machine. -/
inductive Op where
  | const (d : ℕ) (c : ℤ)
  | copy (d s : ℕ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | div (d a b : ℕ)
  | mod (d a b : ℕ)
  | jle (a b target : ℕ)
  | load (d a : ℕ)
  | store (a s : ℕ)
  | halt

structure St where
  pc : ℕ
  mem : ℕ → ℤ

def St.set (s : St) (d : ℕ) (v : ℤ) : St := ⟨s.pc + 1, update s.mem d v⟩

def stepOp (P : List Op) (s : St) : St :=
  match P[s.pc]? with
  | none => s
  | some .halt => s
  | some (.const d c) => s.set d c
  | some (.copy d a) => s.set d (s.mem a)
  | some (.add d a b) => s.set d (s.mem a + s.mem b)
  | some (.sub d a b) => s.set d (s.mem a - s.mem b)
  | some (.mul d a b) => s.set d (s.mem a * s.mem b)
  | some (.div d a b) => s.set d (s.mem a / s.mem b)
  | some (.mod d a b) => s.set d (s.mem a % s.mem b)
  | some (.jle a b t) => ⟨if s.mem a ≤ s.mem b then t else s.pc + 1, s.mem⟩
  | some (.load d a) => s.set d (s.mem (s.mem a).toNat)
  | some (.store a v) => s.set (s.mem a).toNat (s.mem v)

def isHalt (P : List Op) (s : St) : Prop := P[s.pc]? = none ∨ P[s.pc]? = some .halt

/-- All static addresses, constants and jump targets of an instruction are at most `V`. -/
def Op.Fits (V : ℕ) : Op → Prop
  | .const d c => d ≤ V ∧ c.natAbs ≤ V
  | .copy d s => d ≤ V ∧ s ≤ V
  | .add d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .sub d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .mul d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .div d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .mod d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .jle a b t => a ≤ V ∧ b ≤ V ∧ t ≤ V
  | .load d a => d ≤ V ∧ a ≤ V
  | .store a s => a ≤ V ∧ s ≤ V
  | .halt => True

/-- Emulated register `d` into the real register `x` (scratch address register `R+8`). -/
def rd (R x d : ℕ) : Stmt :=
  .seq (.const (R+8) d) <| .seq (.add (R+8) R (R+8)) <| .load x (R+8)

/-- Mark the run as failed. -/
def fail (R : ℕ) : Stmt := .const (R+4) 2

/-- Write the result register `R+14` into emulated register `d` if it is within the bound. -/
def wrb (R d : ℕ) : Stmt :=
  .ifle (R+7) (R+14)
    (.ifle (R+14) (R+6)
      (.seq (.const (R+8) d) <| .seq (.add (R+8) R (R+8)) <| .seq (.store (R+8) (R+14)) <|
        .add (R+3) (R+3) (R+2))
      (fail R))
    (fail R)

/-- Clamp the emulated address in `R+11` at zero and turn it into a real address in `R+8`. -/
def addr (R : ℕ) : Stmt :=
  .seq (.ifle (R+11) (R+1) (.copy (R+11) (R+1)) .skip) (.add (R+8) R (R+11))

def body (R : ℕ) : Op → Stmt
  | .const d c => .seq (.const (R+14) c) (wrb R d)
  | .copy d s => .seq (rd R (R+14) s) (wrb R d)
  | .add d a b => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .seq (.add (R+14) (R+11) (R+12)) (wrb R d)
  | .sub d a b => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .seq (.sub (R+14) (R+11) (R+12)) (wrb R d)
  | .mul d a b => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .seq (.mul (R+14) (R+11) (R+12)) (wrb R d)
  | .div d a b => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .seq (.div (R+14) (R+11) (R+12)) (wrb R d)
  | .mod d a b => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .seq (.mod (R+14) (R+11) (R+12)) (wrb R d)
  | .jle a b t => .seq (rd R (R+11) a) <| .seq (rd R (R+12) b) <|
      .ifle (R+11) (R+12) (.const (R+3) t) (.add (R+3) (R+3) (R+2))
  | .load d a => .seq (rd R (R+11) a) <| .seq (addr R) <| .seq (.load (R+14) (R+8)) (wrb R d)
  | .store a s => .seq (rd R (R+11) a) <| .seq (rd R (R+14) s) <| .seq (addr R) <|
      .seq (.store (R+8) (R+14)) (.add (R+3) (R+3) (R+2))
  | .halt => .const (R+4) 1

/-- One non-halting instruction, charged to the clock `R+5`. -/
def clocked (R : ℕ) (o : Op) : Stmt :=
  match o with
  | .halt => .const (R+4) 1
  | o => .ifle (R+5) (R+1) (fail R) (.seq (.sub (R+5) (R+5) (R+2)) (body R o))

/-- Jump table: `R+3` holds the program counter, known to be at least `i`. -/
def dispatch (R : ℕ) : List Op → ℕ → Stmt
  | [], _ => .const (R+4) 1
  | o :: os, i => .seq (.const (R+13) i) <| .ifle (R+3) (R+13) (clocked R o) (dispatch R os (i+1))

def init (R : ℕ) : Stmt :=
  .seq (.const (R+1) 0) <| .seq (.const (R+2) 1) <| .seq (.const (R+3) 0) <|
  .seq (.const (R+4) 0) <| .sub (R+7) (R+1) (R+6)

def sim (R : ℕ) (P : List Op) : Stmt :=
  .seq (init R) (.whilelt (R+4) (R+2) (dispatch R P 0))

/-- All emulated registers are within the bound. -/
def Bd (V : ℕ) (s : St) : Prop := ∀ j, (s.mem j).natAbs ≤ V

/-- The program halts after `t ≤ c` instructions from `s` with all values within the bound. -/
def Halts (P : List Op) (V : ℕ) (s : St) (t : ℕ) : Prop :=
  isHalt P ((stepOp P)^[t] s) ∧ ∀ u ≤ t, Bd V ((stepOp P)^[u] s)

/-- Registers outside the scratch registers and the emulated block. -/
def Frame (R b V : ℕ) (σ0 σ' : Regs) : Prop :=
  ∀ x, (x < R+1 ∨ (R+16 ≤ x ∧ x < b) ∨ b + V < x) → σ' x = σ0 x

end MinDegST.Sim

/-! ## The driver of the whole program -/

namespace MinDegST.L161

open MinDegST.RAM MinDegST.Enc Function

/-- Multiply `R[d]` by `R[x]`, `w` times. -/
def mulN (d x : ℕ) : ℕ → Stmt
  | 0 => .skip
  | w + 1 => .seq (mulN d x w) (.mul d d x)

/-- Copy `R[c]` words from the address `R[s]` to the address `R[d]`. -/
def copyW (s d c : ℕ) : Stmt :=
  .seq (.const 140 0) <| .whilelt 140 c <|
    .seq (.add 141 s 140) <| .seq (.load 141 141) <| .seq (.add 142 d 140) <|
    .seq (.store 142 141) (.add 140 140 116)

/-- The data of the driver: the two subroutine calls (as statements) and the numbers it needs. -/
structure Consts where
  c3 : Stmt
  c6 : Stmt
  w1 : ℕ
  w2 : ℕ
  s1 : ℕ
  s2 : ℕ
  N1 : ℕ
  N2 : ℕ
  e : ℕ

variable (C : Consts)

/-- Read the instance from the relocated input. -/
def loadS : Stmt :=
  .seq (.copy 121 1) <| .seq (.const 116 1) <| .seq (.add 133 121 116) <|
  .seq (.load 117 133) <| .seq (.add 133 133 116) <| .seq (.load 118 133) <|
  .seq (.add 122 133 116) <| .seq (.add 134 118 118) <| .seq (.add 133 122 134) <|
  .seq (.load 119 133) <| .seq (.add 133 133 116) <| .seq (.load 120 133) <|
  .seq (.add 123 133 116) (.sub 124 117 120)

/-- `θ' = min ⌈10n/f⌉ n` in register 125. -/
def thetaS : Stmt :=
  .seq (.const 133 10) <| .seq (.mul 133 133 117) <| .seq (.add 133 133 124) <|
  .seq (.sub 133 133 116) <| .seq (.div 125 133 124) (.ifle 125 117 .skip (.copy 125 117))

/-- Word bounds of the two subroutines and the places of their blocks. -/
def sizeS : Stmt :=
  .seq (.const 133 4) <| .seq (.add 134 117 117) <| .seq (.add 134 134 133) <|
  .seq (.const 127 1) <| .seq (mulN 127 134 C.w1) <| .seq (.const 133 C.s1) <|
  .seq (.add 127 127 133) <|
  .seq (.add 134 117 118) <| .seq (.add 134 134 134) <| .seq (.const 133 4) <|
  .seq (.add 134 134 133) <| .seq (.const 129 1) <| .seq (mulN 129 134 C.w2) <|
  .seq (.const 133 C.s2) <| .seq (.add 129 129 133) <|
  .seq (.load 135 121) <| .seq (.add 126 121 135) <| .seq (.const 133 40) <|
  .seq (.add 126 126 133) <| .seq (.add 128 126 127) <| .seq (.add 128 128 116) <|
  .seq (.add 130 128 129) (.add 130 130 116)

/-- Input of the first subroutine and the call. -/
def call1S : Stmt :=
  .seq (.add 136 120 120) <| .seq (.const 133 4) <| .seq (.add 133 133 136) <|
  .seq (.store 126 133) <|
  .seq (.add 137 126 116) <| .seq (.store 137 117) <|
  .seq (.add 137 137 116) <| .seq (.store 137 119) <|
  .seq (.add 137 137 116) <| .seq (.store 137 125) <|
  .seq (.add 137 137 116) <| .seq (.store 137 120) <|
  .seq (.add 137 137 116) <| .seq (copyW 123 137 136) <|
  .seq (.copy 100 126) <| .seq (.copy 106 127) <| .seq (.add 134 117 116) <|
  .seq (.const 133 C.N1) <| .seq (.mul 105 133 134) C.c3

/-- `R[105] := N2·(m+1)·(n+2)^e + N2`. -/
def clockS : Stmt :=
  .seq (.const 133 2) <| .seq (.add 134 117 133) <| .seq (.add 137 118 116) <|
  .seq (.const 133 C.N2) <| .seq (.mul 105 133 137) <| .seq (mulN 105 134 C.e)
  (.add 105 105 133)

/-- Input of the second subroutine. -/
def call2P : Stmt :=
  .seq (.load 135 121) <| .seq (.load 138 126) <|
  .seq (.add 133 135 138) <| .seq (.store 128 133) <|
  .seq (.add 136 121 116) <| .seq (.add 137 128 116) <| .seq (copyW 136 137 135) <|
  .seq (.add 136 126 116) <| .seq (.add 137 137 135) <| .seq (copyW 136 137 138) <|
  .seq (.copy 100 128) <| .seq (.copy 106 129) (clockS C)

def call2S : Stmt := .seq (call2P C) C.c6

/-- `R[21+i] := R[20+i] + n` for `i < c`. -/
def incS : ℕ → Stmt
  | 0 => .skip
  | i + 1 => .seq (incS i) (.add (21 + i) (20 + i) 117)

def regsA : Stmt :=
  .seq (.const 10 1) <| .seq (.const 11 0) <| .seq (.const 12 2) <| .seq (.copy 13 117) <|
  .seq (.copy 14 119) <| .seq (.const 133 12) <| .seq (.mul 15 133 117) <| .seq (.copy 16 118) <|
  .seq (.copy 17 122) <| .seq (.copy 18 123) <| .seq (.copy 19 120) (.copy 20 130)

def regsB : Stmt :=
  .seq (.add 133 117 117) <| .seq (.add 32 31 133) <| .seq (.add 33 32 133) <|
  .seq (.add 34 33 117) <| .seq (.add 34 34 117) <| .seq (.add 34 34 117) <|
  .seq (.add 35 126 116) (.add 36 128 116)

/-- Output addresses. -/
def regsC : Stmt :=
  .seq (.const 133 100) <| .seq (.add 134 117 118) <| .seq (.mul 134 133 134) <|
  .seq (.add 131 34 134) <| .seq (.add 131 131 133) <| .seq (.add 132 131 134)
  (.add 37 132 133)

/-- Registers of the chain program. -/
def regsS : Stmt := .seq regsA <| .seq (incS 11) <| .seq regsB regsC

/-- Collect the three output blocks. -/
def assembleP : Stmt :=
  .seq (.load 135 126) <| .seq (.load 138 128) <| .seq (.sub 139 61 37) <|
  .seq (.add 133 135 138) <| .seq (.add 133 133 139) <| .seq (.store 131 133) <|
  .seq (.add 136 126 116) <| .seq (.add 137 131 116) <| .seq (copyW 136 137 135) <|
  .seq (.add 136 128 116) <| .seq (.add 137 137 135) <| .seq (copyW 136 137 138) <|
  .seq (.add 137 137 138) <| .seq (copyW 37 137 139) (.copy 1 131)

def assembleS : Stmt := .seq assembleP writeOut

def main : Stmt :=
  .seq relocate <| .seq loadS <| .seq thetaS <| .seq (sizeS C) <| .seq (call1S C) <|
  .seq (call2S C) <| .seq regsS <| .seq chains assembleS

def T2 (C : Consts) (n m : ℕ) : ℕ := C.N2 * (m + 1) * (n + 2) ^ C.e + C.N2

/-- The input as naturals. -/
def inp (n k : ℕ) (es fs : List (ℕ × ℕ)) : List ℕ :=
  [n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs

def molsL (ms : List (ℕ × ℕ × ℕ)) : List ℕ := ms.length :: triples ms

def thetaOf (n a : ℕ) : ℕ := min ((10 * n + (n - a) - 1) / (n - a)) n

structure Sizes (C : Consts) (n m a L B V1 V2 b1 b2 H : ℕ) : Prop where
  eL : L = 4 + 2 * m + 2 * a
  eB : B = 32 * (m + 2 * L) + 32
  e1 : V1 = (2 * n + 4) ^ C.w1 + C.s1
  e2 : V2 = (2 * (n + m) + 4) ^ C.w2 + C.s2
  e3 : b1 = B + L + 40
  e4 : b2 = b1 + V1 + 1
  e5 : H = b2 + V2 + 1

/-- A bound on every number the program computes. -/
def bigV (C : Consts) (n m k V1 V2 H : ℕ) : ℕ :=
  4 * H + V1 * V1 + V2 * V2 + C.N1 * (n + 1) + C.N1 + T2 C n m + 1000 * (n + m) + 8 * n * n + k + 2000

/-- The values the driver keeps. -/
structure DReg (n m k a B : ℕ) (σ : Regs) : Prop where
  r116 : σ 116 = ((1 : ℕ) : ℤ)
  r117 : σ 117 = (n : ℤ)
  r118 : σ 118 = (m : ℤ)
  r119 : σ 119 = (k : ℤ)
  r120 : σ 120 = (a : ℤ)
  r121 : σ 121 = (B : ℤ)
  r122 : σ 122 = ((B + 3 : ℕ) : ℤ)
  r123 : σ 123 = ((B + 3 + 2 * m + 2 : ℕ) : ℤ)
  r124 : σ 124 = ((n - a : ℕ) : ℤ)

structure DSize (V1 V2 b1 b2 H : ℕ) (σ : Regs) : Prop where
  r126 : σ 126 = (b1 : ℤ)
  r127 : σ 127 = (V1 : ℤ)
  r128 : σ 128 = (b2 : ℤ)
  r129 : σ 129 = (V2 : ℤ)
  r130 : σ 130 = (H : ℤ)

/-- A list of naturals as integers. -/
abbrev Z (l : List ℕ) : List ℤ := l.map fun x : ℕ => (x : ℤ)

/-- What the driver assumes of a subroutine call `c`. The call finds its block address in `R100`,
the word bound `W` of the called program in `R106`, its time budget `T` in `R105`, and its input `I`
(length-prefixed) in the block `b, …, b + W`, zero elsewhere. It runs in `O(len · (Bd + 1))` steps,
changes only `R101 … R115` and the block, and leaves a good output (length-prefixed) in the block. -/
structure CallSpec (c : Stmt) (len W T : ℕ) (I : List ℕ) (Bd : ℕ) (Good : List ℤ → Prop) :
    Prop where
  lenle : I.length ≤ W
  vals : ∀ x ∈ I, x ≤ W
  run : ∀ (b V : ℕ) (σ : Regs), σ 100 = (b : ℤ) → σ 106 = (W : ℤ) → σ 105 = (T : ℤ) → 116 ≤ b →
    b + W * W + 2 * W + 2 ≤ V → T ≤ V → σ b = (I.length : ℤ) → Seg σ (b + 1) I →
    (∀ j, I.length < j → j ≤ W → σ (b + j) = 0) →
    Runs V c σ (fun t σ' => t ≤ (4 * len + 48) * (Bd + 1) + 5 ∧
      (∀ y, (y < 101 ∨ 116 ≤ y) → (y < b ∨ b + W < y) → σ' y = σ y) ∧
      ∃ out : List ℤ, Good out ∧ ∀ l : List ℕ, out = Z l → l ≠ [] →
        σ' b = (l.length : ℤ) ∧ Seg σ' (b + 1) l ∧ l.length ≤ W ∧ (∀ x ∈ l, x ≤ W))

end MinDegST.L161


