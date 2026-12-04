-- Prove2me | Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram
-- name    : MinDegST_DriverProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T00:08:04.549883+00:00
-- url     : https://prove2.me/theorems/fb77d8ef-e3be-51e9-a37f-d4be4a4f6011
-- title:
--   Driver program for the minimum-degree spanning tree theorem
-- statement:
--   Definitions used to prove Theorem 1.1. A program in the structured language `MinDegST.RAM.Stmt` binary-searches the degree threshold $k$; for each $k$ it grows a forest by clocked emulation of two subroutine programs and verifies every returned forest (edges of the graph, acyclicity by union-find, degree at most $k+1$, required progress). The bundle also holds the definitions the phase statements mention: edge-list and forest predicates, run parameters and memory layout, static-memory and hypothesis structures, outcome predicates and cost bounds. It states no theorems.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); driver program for Theorem 1.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Logic.Relation

/-! The driver program of Theorem 1.1: binary search on the degree threshold `k`; for each `k`,
grow a forest by calls of two subroutines (clocked emulation), verifying every returned forest.

Registers: `2` n, `3` one, `4` m, `5` zero, `7` adjacency matrix, `8` union-find parents,
`9` sizes, `10` degrees, `11` current forest, `12` best tree, `13` V, `14` clock 1, `15` clock 2,
`16` C·n, `17` V+1, `18` input edges, `19` 2m; `20` k, `21` forest edges e, `22` ok, `23` next
free block, `24` n-e, `25` lo, `26` hi, `27` mid, `28` go; `100…115` scratch of the emulation. -/

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim

/-- Copy `R[c]` cells from address `R[s]` to address `R[d]`. -/
def copyBlk (s d c : ℕ) : Stmt :=
  .seq (.const 30 0) <| .whilelt 30 c <|
    .seq (.add 31 s 30) <| .seq (.load 32 31) <| .seq (.add 31 d 30) <| .seq (.store 31 32) <|
      .add 30 30 3

def buildInput : Stmt :=
  .seq (.add 33 21 21) <| .seq (.const 34 4) <| .seq (.add 34 34 19) <| .seq (.add 34 34 33) <|
  .seq (.store 23 34) <| .seq (.add 35 23 3) <| .seq (.store 35 2) <| .seq (.add 35 35 3) <|
  .seq (.store 35 4) <| .seq (.add 36 35 3) <| .seq (copyBlk 18 36 19) <|
  .seq (.add 36 36 19) <| .seq (.store 36 20) <| .seq (.add 36 36 3) <| .seq (.store 36 21) <|
  .seq (.add 36 36 3) (copyBlk 11 36 33)

def callSub (P1 P2 : List Op) : Stmt :=
  .seq (.copy 100 23) <| .seq (.copy 106 13) <| .seq (.mul 37 24 24) <|
  .ifle 37 2 (.seq (.copy 105 15) (sim 100 P2)) (.seq (.copy 105 14) (sim 100 P1))

def findBody : Stmt := .seq (.sub 60 70 3) <| .seq (.add 69 8 60) (.load 70 69)

/-- Replace `R[60]` by the root of its class. -/
def find : Stmt := .seq (.add 69 8 60) <| .seq (.load 70 69) (.whilelt 5 70 findBody)

def fail : Stmt := .const 22 0

def union : Stmt :=
  .seq (.add 62 9 55) <| .seq (.load 63 62) <| .seq (.add 64 9 56) <| .seq (.load 65 64) <|
  .seq (.add 66 63 65) <|
  .ifle 63 65
    (.seq (.add 67 8 55) <| .seq (.add 68 56 3) <| .seq (.store 67 68) (.store 64 66))
    (.seq (.add 67 8 56) <| .seq (.add 68 55 3) <| .seq (.store 67 68) (.store 62 66))

def link : Stmt :=
  .seq union <| .seq (.add 58 58 3) <| .seq (.store 57 58) <| .seq (.add 61 61 3) (.store 59 61)

def degTest : Stmt :=
  .seq (.add 57 10 50) <| .seq (.load 58 57) <| .seq (.add 59 10 51) <| .seq (.load 61 59) <|
  .ifle 58 20 (.ifle 61 20 link fail) fail

def rootTest : Stmt :=
  .seq (.copy 60 50) <| .seq find <| .seq (.copy 55 60) <| .seq (.copy 60 51) <| .seq find <|
  .seq (.copy 56 60) <| .ifle 55 56 (.ifle 56 55 fail degTest) degTest

def adjTest : Stmt :=
  .seq (.mul 53 50 2) <| .seq (.add 53 53 51) <| .seq (.add 53 7 53) <| .seq (.load 54 53) <|
  .ifle 3 54 rootTest fail

def edgeStmt : Stmt :=
  .seq (.load 50 49) <| .seq (.add 51 49 3) <| .seq (.load 51 51) <|
  .ifle 5 50 (.ifle 5 51 (.seq (.add 52 50 3) <| .ifle 52 2
    (.seq (.add 52 51 3) <| .ifle 52 2 adjTest fail) fail) fail) fail

def resetBody : Stmt :=
  .seq (.add 48 8 47) <| .seq (.store 48 5) <| .seq (.add 48 9 47) <| .seq (.store 48 3) <|
  .seq (.add 48 10 47) <| .seq (.store 48 5) (.add 47 47 3)

def reset : Stmt := .seq (.const 47 0) (.whilelt 47 2 resetBody)

def edgeBody : Stmt :=
  .seq (.ifle 22 5 .skip edgeStmt) <| .seq (.add 49 49 41) (.add 47 47 3)

def edgesLoop : Stmt :=
  .seq (.const 47 0) <| .seq (.add 49 23 3) (.whilelt 47 42 edgeBody)

def accept : Stmt :=
  .seq (.add 49 23 3) <| .seq (copyBlk 49 11 43) (.copy 21 42)

def checkEdges : Stmt := .seq reset <| .seq edgesLoop <| .ifle 22 5 .skip accept

def check : Stmt :=
  .seq (.load 40 23) <| .seq (.const 41 2) <| .seq (.div 42 40 41) <| .seq (.mul 43 42 41) <|
  .ifle 40 43
    (.seq (.add 44 21 3) <| .ifle 44 42
      (.seq (.add 44 42 3) <| .ifle 44 2
        (.seq (.sub 45 42 21) <| .seq (.mul 45 16 45) <| .seq (.mul 46 24 24) <|
          .ifle 46 45 checkEdges fail) fail) fail) fail

def verify : Stmt := .ifle 104 3 check fail

def goTest : Stmt :=
  .seq (.const 28 0) <| .ifle 22 5 .skip <|
    .seq (.add 33 21 3) <| .seq (.add 33 33 3) <| .ifle 33 2 (.const 28 1) .skip

def trialBody (P1 P2 : List Op) : Stmt :=
  .seq (.sub 24 2 21) <| .seq buildInput <| .seq (callSub P1 P2) <| .seq verify <|
  .seq (.add 23 23 17) goTest

/-- Try the threshold `R[20]`. -/
def trial (P1 P2 : List Op) : Stmt :=
  .seq (.const 21 0) <| .seq (.const 22 1) <| .seq (.const 28 1) <|
  .whilelt 5 28 (trialBody P1 P2)

def copyBest : Stmt :=
  .seq (.add 33 21 21) <| .seq (.add 34 12 3) (copyBlk 11 34 33)

def searchBody (P1 P2 : List Op) : Stmt :=
  .seq (.add 27 25 26) <| .seq (.const 33 2) <| .seq (.div 27 27 33) <| .seq (.copy 20 27) <|
  .seq (trial P1 P2) <| .ifle 22 5 (.add 25 27 3) (.seq copyBest (.copy 26 27))

def finishOut : Stmt :=
  .seq (.sub 33 2 3) <| .seq (.add 33 33 33) <| .seq (.store 12 33) (.copy 1 12)

def search (P1 P2 : List Op) : Stmt :=
  .seq (.sub 20 2 3) <| .seq (trial P1 P2) <| .seq copyBest <| .seq (.const 25 0) <|
  .seq (.sub 26 2 3) <| .seq (.whilelt 25 26 (searchBody P1 P2)) finishOut

/-- `R[d] := R[d] · R[x]^t`. -/
def mulPow (d x : ℕ) : ℕ → Stmt
  | 0 => .skip
  | t + 1 => .seq (mulPow d x t) (.mul d d x)

def sizeBody : Stmt := .seq (.div 34 34 36) (.add 35 35 3)

def matBody : Stmt :=
  .seq (.load 35 34) <| .seq (.add 36 34 3) <| .seq (.load 36 36) <|
  .seq (.mul 37 35 2) <| .seq (.add 37 37 36) <| .seq (.add 37 7 37) <| .seq (.store 37 3) <|
  .seq (.mul 37 36 2) <| .seq (.add 37 37 35) <| .seq (.add 37 7 37) <| .seq (.store 37 3) <|
  .seq (.add 34 34 3) <| .seq (.add 34 34 3) (.add 33 33 3)

def matrix : Stmt := .seq (.const 33 0) <| .seq (.copy 34 18) (.whilelt 33 4 matBody)

def layout : Stmt :=
  .seq (.add 7 1 0) <| .seq (.const 33 100) <| .seq (.add 7 7 33) <|
  .seq (.mul 33 2 2) <| .seq (.add 8 7 33) <| .seq (.add 9 8 2) <| .seq (.add 10 9 2) <|
  .seq (.add 11 10 2) <| .seq (.add 33 2 2) <| .seq (.add 12 11 33) <| .seq (.add 23 12 33) <|
  .seq (.const 34 8) (.add 23 23 34)

def bounds (W Z C K1 K2 c2 : ℕ) : Stmt :=
  .seq (.add 33 2 4) <| .seq (.const 34 2) <| .seq (.add 33 33 34) <| .seq (.add 33 33 33) <|
  .seq (.const 13 1) <| .seq (mulPow 13 33 W) <| .seq (.const 34 Z) <| .seq (.add 13 13 34) <|
  .seq (.add 17 13 3) <|
  .seq (.mul 34 4 2) <| .seq (.add 34 34 3) <| .seq (.const 35 K1) <| .seq (.mul 14 35 34) <|
  .seq (.add 34 2 3) <| .seq (.add 34 34 3) <| .seq (.const 35 0) <| .seq (.const 36 2) <|
  .seq (.whilelt 5 34 sizeBody) <|
  .seq (.copy 37 4) <| .seq (mulPow 37 35 c2) <| .seq (.add 37 37 3) <| .seq (.const 38 K2) <|
  .seq (.mul 15 38 37) <|
  .seq (.const 34 C) (.mul 16 34 2)

def setup (W Z C K1 K2 c2 : ℕ) : Stmt := .seq layout <| .seq (bounds W Z C K1 K2 c2) matrix

def parse : Stmt :=
  .seq (.const 3 1) <| .seq (.const 5 0) <| .seq (.add 33 1 3) <| .seq (.load 2 33) <|
  .seq (.add 33 33 3) <| .seq (.load 4 33) <| .seq (.add 18 33 3) (.add 19 4 4)

def trivialOut : Stmt :=
  .seq (.add 12 1 0) <| .seq (.const 33 100) <| .seq (.add 12 12 33) (.copy 1 12)

def mainStmt (W Z C K1 K2 c2 : ℕ) (P1 P2 : List Op) : Stmt :=
  .seq parse <| .ifle 2 3 trivialOut (.seq (setup W Z C K1 K2 c2) (search P1 P2))

def driver (W Z C K1 K2 c2 : ℕ) (P1 P2 : List Op) : Stmt :=
  .seq relocate (.seq (mainStmt W Z C K1 K2 c2 P1 P2) writeOut)

/-! ## Abstract data and memory predicates -/

/-- The cells of a list of edges. -/
def pairs (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun e => [e.1, e.2]

/-- The initial registers of a natural input. -/
def memOf (I : List ℕ) : ℕ → ℤ := fun j => if j = 0 then (I.length : ℤ) else ((I.getD (j - 1) 0 : ℕ) : ℤ)

/-- The input of a subroutine: graph, threshold, forest. -/
def inp (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (F : List (ℕ × ℕ)) : List ℕ :=
  [n, E.length] ++ pairs E ++ [k, F.length] ++ pairs F

/-- Connectivity by the edges of `p`. -/
def Conn (p : List (ℕ × ℕ)) : ℕ → ℕ → Prop := Relation.EqvGen fun a b => (a, b) ∈ p

/-- Every edge joins two different components of the edges before it. -/
def ForestL (l : List (ℕ × ℕ)) : Prop := ∀ p e s, l = p ++ e :: s → ¬ Conn p e.1 e.2

def degL (l : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  l.countP (fun e => e.1 == v) + l.countP (fun e => e.2 == v)

def Adj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- A forest of the graph with maximum degree at most `k+1`. -/
structure Good (n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) (F : List (ℕ × ℕ)) : Prop where
  edge : ∀ e ∈ F, e.1 < n ∧ e.2 < n ∧ Adj E e.1 e.2
  forest : ForestL F
  deg : ∀ v, degL F v ≤ k + 1

/-- The registers `mem` hold as output the edge list `F`. -/
def Shows (mem : ℕ → ℤ) (F : List (ℕ × ℕ)) : Prop :=
  mem 0 = ((2 * F.length : ℕ) : ℤ) ∧ ∀ j < 2 * F.length, mem (j + 1) = ((pairs F).getD j 0 : ℕ)

/-- The cells from `a` hold the edge list `F`. -/
def EMem (σ : Regs) (a : ℕ) (F : List (ℕ × ℕ)) : Prop :=
  ∀ j < 2 * F.length, σ (a + j) = ((pairs F).getD j 0 : ℕ)

/-- The parameters of a run of the driver. -/
structure Par where
  n : ℕ
  E : List (ℕ × ℕ)
  B : ℕ
  V : ℕ
  C : ℕ
  T1 : ℕ
  T2 : ℕ
  B1 : ℕ
  P1 : List Op
  P2 : List Op

namespace Par

variable (q : Par)

abbrev m : ℕ := q.E.length
def HA : ℕ := q.B + (2 + 2 * q.m) + 100
def PA : ℕ := q.HA + q.n * q.n
def SZ : ℕ := q.PA + q.n
def DG : ℕ := q.SZ + q.n
def FC : ℕ := q.DG + q.n
def BS : ℕ := q.FC + 2 * q.n
def BL : ℕ := q.BS + 2 * q.n + 8
/-- Calls of one trial. -/
def J1 : ℕ := (q.C + 1) * (Nat.sqrt q.n + 1)
/-- Calls of the whole search. -/
def Jmax : ℕ := (q.n + 3) * q.J1
/-- The cost bound of one iteration. -/
def Cit : ℕ := 100 * (q.m + q.n * (Nat.size q.n + 2)) + (4 * q.P1.length + 48) * (q.B1 + 1) +
  (4 * q.P2.length + 48) * (q.T2 + 1) + 300
def Ctrial : ℕ := (q.J1 + 1) * (q.Cit + 2) + 10

end Par

/-- The constant registers and the static memory. -/
structure Static (q : Par) (σ : Regs) : Prop where
  r2 : σ 2 = q.n
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r4 : σ 4 = q.m
  r5 : σ 5 = ((0 : ℕ) : ℤ)
  r7 : σ 7 = q.HA
  r8 : σ 8 = q.PA
  r9 : σ 9 = q.SZ
  r10 : σ 10 = q.DG
  r11 : σ 11 = q.FC
  r12 : σ 12 = q.BS
  r13 : σ 13 = q.V
  r14 : σ 14 = q.T1
  r15 : σ 15 = q.T2
  r16 : σ 16 = (q.C * q.n : ℕ)
  r17 : σ 17 = (q.V + 1 : ℕ)
  r18 : σ 18 = (q.B + 3 : ℕ)
  r19 : σ 19 = (2 * q.m : ℕ)
  edges : EMem σ (q.B + 3) q.E
  mat1 : ∀ u < q.n, ∀ v < q.n, Adj q.E u v → σ (q.HA + (u * q.n + v)) = 1
  mat0 : ∀ u < q.n, ∀ v < q.n, ¬ Adj q.E u v → σ (q.HA + (u * q.n + v)) = 0

/-- The cells which hold static data. -/
def IsStatic (q : Par) (a : ℕ) : Prop :=
  (2 ≤ a ∧ a < 20) ∨ (q.B ≤ a ∧ a < q.PA)

/-- The hypotheses on the parameters and on the two subroutines. -/
structure Hyp (q : Par) (Vo : ℕ) (Has : ℕ → Prop) : Prop where
  n2 : 2 ≤ q.n
  mn : q.n ≤ q.m + 1
  Elt : ∀ e ∈ q.E, e.1 < q.n ∧ e.2 < q.n
  Bge : 128 + 100 * q.m ≤ q.B
  C1 : 1 ≤ q.C
  Vin : 4 + 2 * q.m + 2 * q.n ≤ q.V
  big : q.BL + (q.Jmax + 2) * (q.V + 1) + q.V * q.V + 2 * q.V + 2 ≤ Vo
  bigC : q.C * q.n * q.n + q.n * q.n + 100 ≤ Vo
  T1le : q.T1 ≤ Vo
  T2le : q.T2 ≤ Vo
  fit1 : q.P1.length ≤ q.V ∧ ∀ o ∈ q.P1, o.Fits q.V
  fit2 : q.P2.length ≤ q.V ∧ ∀ o ∈ q.P2, o.Fits q.V
  sub1 : ∀ k F, k < q.n → Good q.n q.E k F → F.length + 2 ≤ q.n →
    ∃ t, t ≤ q.T1 ∧ t ≤ q.B1 ∧ Halts q.P1 q.V ⟨0, memOf (inp q.n q.E k F)⟩ t ∧
      (Has k → ∃ F', Good q.n q.E k F' ∧ F.length + 1 ≤ F'.length ∧ F'.length + 1 ≤ q.n ∧
        (q.n - F.length) * (q.n - F.length) ≤ q.C * q.n * (F'.length - F.length) ∧
        Shows ((stepOp q.P1)^[t] ⟨0, memOf (inp q.n q.E k F)⟩).mem F')
  sub2 : ∀ k F, k < q.n → Good q.n q.E k F → F.length + 2 ≤ q.n → Has k →
    ∃ t, t ≤ q.T2 ∧ Halts q.P2 q.V ⟨0, memOf (inp q.n q.E k F)⟩ t ∧
      ∃ F', Good q.n q.E k F' ∧ F'.length = F.length + 1 ∧ F'.length + 1 ≤ q.n ∧
        Shows ((stepOp q.P2)^[t] ⟨0, memOf (inp q.n q.E k F)⟩).mem F'

/-! ## Definitions used by the specifications of the program phases -/

open Function

/-- Required progress of a returned forest. -/
def Progress (q : Par) (F F' : List (ℕ × ℕ)) : Prop :=
  F.length + 1 ≤ F'.length ∧ F'.length + 1 ≤ q.n ∧
    (q.n - F.length) * (q.n - F.length) ≤ q.C * q.n * (F'.length - F.length)

/-- The result of verifying a subroutine output held in `s`. -/
def Verified (q : Par) (k : ℕ) (F : List (ℕ × ℕ)) (s : ℕ → ℤ) (σ σ' : Regs) : Prop :=
  (σ' 22 = 1 ∧ ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ σ' 21 = F'.length ∧ EMem σ' q.FC F') ∨
  (σ' 22 = 0 ∧ σ' 21 = σ 21 ∧ (∀ j < 2 * q.n, σ' (q.FC + j) = σ (q.FC + j)) ∧
    ¬ ∃ F', Good q.n q.E k F' ∧ Progress q F F' ∧ Shows s F')

def vcost (q : Par) : ℕ := q.n * (16 * Nat.size q.n + 150) + 80

/-- Cells which a trial does not change. -/
def KeepT (q : Par) (a : ℕ) : Prop :=
  a < 21 ∨ (25 ≤ a ∧ a < 28) ∨ (q.B ≤ a ∧ a < q.PA) ∨ (q.BS ≤ a ∧ a < q.BL)

/-- The tree found: threshold at most the optimum. -/
def Found (q : Par) (Has : ℕ → Prop) (F : List (ℕ × ℕ)) : Prop :=
  ∃ k, Good q.n q.E k F ∧ F.length + 1 = q.n ∧ ∀ h, Has h → k ≤ h

def Csearch (q : Par) : ℕ := (Nat.size q.n + 2) * (q.Ctrial + 20 * q.n + 40) + 60

/-- The parameters of the run on a given instance. -/
def parOf (n : ℕ) (E : List (ℕ × ℕ)) (B W Z C K1 K2 c2 B1 : ℕ) (P1 P2 : List Op) : Par :=
  ⟨n, E, B, (2 * (n + E.length + 2)) ^ W + Z, C, K1 * (E.length * n + 1),
    K2 * (E.length * Nat.size (n + 2) ^ c2 + 1), B1, P1, P2⟩

def setupCost (n m W c2 : ℕ) : ℕ := 20 * m + 4 * Nat.size (n + 2) + W + c2 + 60

def mainCost (q : Par) (W c2 : ℕ) : ℕ := setupCost q.n q.m W c2 + Csearch q + 20

end MinDegST.Driver


