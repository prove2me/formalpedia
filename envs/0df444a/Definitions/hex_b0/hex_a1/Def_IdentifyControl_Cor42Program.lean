-- Prove2me | Definitions.hex_b0.hex_a1.Def_IdentifyControl_Cor42Program
-- name    : IdentifyControl_Cor42Program
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:43:45.936693+00:00
-- url     : https://prove2.me/theorems/b0a1c5a2-130b-51fc-a336-23e9ace325f5
-- title:
--   Structured real-RAM code and the program of Corollary 4.2
-- statement:
--   This file fixes the concrete algorithm behind Corollary 4.2: a structured program for the real RAM of `Def_IdentifyControl_RealRAM`, together with the compiler that turns it into a flat instruction list.
--
--   1. **Structured code.** The inductive type $\mathsf{Code}$ has the empty program, a single straight-line instruction, sequencing $c;d$, two-way branches on a comparison $N[i] < N[j]$ of index cells or $R[i] < R[j]$ of real cells, and while loops guarded by $N[i] < N[j]$. The data part of a machine state is the pair $(R, N)$ of real and index memories.
--
--   2. **Compilation.** $\mathrm{compile}_{a,b}(p, c)$ places $c$ at address $p$. Branches and loops become conditional jumps `nblt`/`rblt`, and an unconditional jump is the test $N[a] < N[b]$, which is valid while the cells $a, b$ hold $0$ and $1$. The length of the compiled code is $\mathrm{size}(c)$.
--
--   3. **The program of Corollary 4.2.** $P_{42} = \mathrm{compile}_{2,3}(0,\ \mathrm{progA};\mathrm{progB})$.
--      - Phase $\mathrm{progA}$ copies the input, computes the reachability matrix of $G$ ($n$ rounds of relaxation over all arcs), and marks the arc set $D$ of arcs $e$ that can carry $s$–$t$ flow ($s$ reaches $t$, and either $s$ reaches $\mathrm{tail}(e)$ and $\mathrm{head}(e)$ reaches $t$, or $\mathrm{head}(e)$ reaches $\mathrm{tail}(e)$, i.e. $e$ lies on a directed cycle).
--      - Phase $\mathrm{progB}$ runs the greedy algorithm for a maximum-weight linearly independent set $J \subseteq D$ of incidence vectors $\chi_{\mathrm{head}(e)} - \chi_{\mathrm{tail}(e)}$. It then outputs $\{e : e \notin J,\ e \in D \text{ or } w_e < 0\}$.
--
--   4. **Layout.** $\mathrm{Lay}$ records the memory layout between the two phases: the constants $0, 1$, the sizes $n, m$, the base addresses of the weights, the arc lists, the reachability matrix ($\mathrm{RMBa}$), the flags of $D$ ($\mathrm{DBa}$), the chosen and processed flags ($\mathrm{JBa}$, $\mathrm{PBa}$), and the output flags ($\mathrm{OBa}$).
--
--   The definitions serve to state the two phases of the algorithm as separate theorems about the compiled program $P_{42}$.
--
--   **Formalization Note** The file also contains the program pieces shared with the algorithms for Theorem 6.1 and Corollary 3.3 (namespaces `IC61P`, `IC33P`), because the Corollary 4.2 program reuses their prologue, epilogue, and vector subroutines.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 4.1 and the discussion before Corollary 4.2 (construction of E' and the matroid oracle), pp. 9-10 (PDF 10-11); Corollary 4.2, p. 10

import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM

set_option autoImplicit false

/-! # Structured real-RAM programs and the program of Corollary 4.2

Structured code (`ICRAM.Code`) with sequencing, two-way branches on comparisons of index or real
cells, and while loops, compiled to a flat `IdentifyControl.Program` by `ICRAM.Code.compile`.
`IC42P.P42` is the compiled program for Corollary 4.2 (arXiv:2602.16311v1, Corollary 4.2), split
into the first phase `progA` (prologue, reachability matrix, set `D`) and the second phase `progB`
(greedy maximum-weight basis of the incidence vectors and output). `IC42P.Lay` records the memory
layout after the first phase. -/

namespace ICRAM
open IdentifyControl

/-- data part of a machine state -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- structured code; conditions compare two index cells (`N i < N j`) or two real cells -/
inductive Code
  | skip
  | ins (x : Instr)
  | seq (c d : Code)
  | iteN (i j : ℕ) (c d : Code)
  | iteR (i j : ℕ) (c d : Code)
  | whileN (i j : ℕ) (c : Code)

namespace Code

def size : Code → ℕ
  | skip => 0
  | ins _ => 1
  | seq c d => c.size + d.size
  | iteN _ _ c d => c.size + d.size + 2
  | iteR _ _ c d => c.size + d.size + 2
  | whileN _ _ c => c.size + 3

/-- compile at address `p`; unconditional jumps are `nblt a b`, valid while `N a < N b` -/
def compile (a b : ℕ) : ℕ → Code → List Instr
  | _, skip => []
  | _, ins x => [x]
  | p, seq c d => compile a b p c ++ compile a b (p + c.size) d
  | p, iteN i j c d => [Instr.nblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, iteR i j c d => [Instr.rblt i j (p + 2 + d.size)] ++ compile a b (p + 1) d ++
      [Instr.nblt a b (p + 2 + d.size + c.size)] ++ compile a b (p + 2 + d.size) c
  | p, whileN i j c => [Instr.nblt i j (p + 2), Instr.nblt a b (p + 3 + c.size)] ++
      compile a b (p + 2) c ++ [Instr.nblt a b p]

end Code

open Code

/-- a straight-line block -/
def block : List Instr → Code
  | [] => skip
  | x :: l => seq (ins x) (block l)

/-- sequence of codes -/
def seqs : List Code → Code
  | [] => skip
  | c :: l => seq c (seqs l)

end ICRAM



/-! # The greedy program for Theorem 6.1

Index registers (cells): 2 `Z0`(=0), 3 `Z1`(=1), 4 `m`, 5 `L`, 6 `XB` (bit region), 7 `FB`
(first-occurrence flags), 8 `CB` (chosen flags), 9 `CVB` (uncovered-pair flags), 10 `RB`
(weights), 11 `I`, 12 `J`, 13 `E`, 14 `PI`, 15 `PJ`, 16 `Q`, 17–19 temporaries, 20 `V1`,
21 `V2`, 22 `FL`, 23 `DF`, 24 `GO`, 25 `HB`, 26 `BEST`, 27 `KK`, 28 `PK`.
Real registers: 0 (=0), 1 (=1), 2 `CNT`, 3 `CBEST`, 4 `WBEST`, 5 `WE`, 6, 7 temporaries. -/

namespace IC61P
open IdentifyControl ICRAM Code

abbrev nc (i v : ℕ) : Code := ins (.nconst i v)
abbrev na (i j k : ℕ) : Code := ins (.nadd i j k)
abbrev nsb (i j k : ℕ) : Code := ins (.nsub i j k)
abbrev nl (i j : ℕ) : Code := ins (.nload i j)
abbrev nst (i j : ℕ) : Code := ins (.nstore i j)

/-- fold the bits of cells `cs` into cell 1 -/
def foldI (cs : List ℕ) : List Instr := cs.flatMap (fun c => [.nadd 1 1 1, .nadd 1 1 c])

/-- the register cells -/
def regs : List ℕ := List.range' 2 27

/-- prologue, part 1: fold, constants, decode `L` -/
def pro1 : Code := seqs [
  block (foldI regs),
  block [.nconst 2 0, .nconst 3 1, .nadd 4 0 2, .nconst 5 0, .nconst 17 134217728,
    .nconst 18 134217727],
  whileN 18 1 (block [.nsub 1 1 17, .nadd 5 5 3])]

/-- prologue, part 2: `L * m`, bases -/
def pro2 : Code := seqs [
  block [.nconst 19 0, .nconst 11 0],
  whileN 11 5 (block [.nadd 19 19 4, .nadd 11 11 3]),
  block [.nconst 17 29, .nadd 6 19 17, .nadd 6 6 4, .nadd 6 6 5, .nadd 7 6 19, .nadd 8 7 5,
    .nadd 9 8 4, .nconst 17 8, .nadd 10 4 17]]

/-- prologue, part 3: copy the bits stored at cells `≥ 29` -/
def pro3 : Code := seqs [
  block [.nconst 17 2, .nadd 18 19 17, .nconst 11 29, .nconst 17 27, .nadd 12 6 17],
  whileN 11 18 (block [.nload 20 11, .nstore 12 20, .nadd 11 11 3, .nadd 12 12 3])]

/-- extraction of the bit of cell `c` (weight `2 ^ n`) -/
def ext1 (c n : ℕ) : Code := seqs [
  block [.nconst 17 (2 ^ n), .nconst 18 (2 ^ n - 1), .nconst 19 (c - 2), .nadd 19 19 6],
  iteN 18 1 (block [.nsub 1 1 17, .nstore 19 3]) (block [.nstore 19 2])]

/-- extraction of the folded bits, cell `c` has weight `2 ^ (28 - c)` -/
def pro4 : Code := seqs (regs.map (fun c => ext1 c (28 - c)))

/-- prologue, part 5: move the weights to `RB`, real constants -/
def pro5 : Code := seqs [
  block [.rstore 10 0, .nconst 11 1],
  whileN 11 4 (block [.rload 0 11, .nadd 17 10 11, .rstore 17 0, .nadd 11 11 3]),
  block [.rconst 0 0, .rconst 1 1]]

/-- the rows `PI` and `PK` differ at coordinate `E` → `DF := 1` -/
def cmpE : Code := seqs [
  block [.nadd 17 14 13, .nload 20 17, .nadd 17 28 13, .nload 21 17],
  iteN 20 21 (nc 23 1) (iteN 21 20 (nc 23 1) skip),
  na 13 13 3]

/-- first-occurrence flags -/
def firstP : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2],
  whileN 11 5 (seqs [
    block [.nconst 22 1, .nconst 27 0, .nadd 28 6 2],
    whileN 27 11 (seqs [
      block [.nconst 23 0, .nconst 13 0],
      whileN 13 4 cmpE,
      iteN 23 3 (nc 22 0) skip,
      block [.nadd 27 27 3, .nadd 28 28 4]]),
    block [.nadd 17 7 11, .nstore 17 22, .nadd 11 11 3, .nadd 14 14 4]])]

/-- initial uncovered pairs: `i < j`, both first occurrences -/
def uncP : Code := seqs [
  block [.nconst 11 0, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 17 7 11, .nload 20 17],
    whileN 12 5 (seqs [
      block [.nadd 17 7 12, .nload 21 17],
      iteN 11 12 (iteN 2 20 (iteN 2 21 (nst 16 3) (nst 16 2)) (nst 16 2)) (nst 16 2),
      block [.nadd 12 12 3, .nadd 16 16 3]]),
    na 11 11 3]),
  block [.nconst 13 0],
  whileN 13 4 (block [.nadd 17 8 13, .nstore 17 2, .nadd 13 13 3])]

/-- a pass over all pairs; `act` runs when the pair is uncovered and rows `I`, `J` differ at
column `N[col]` -/
def pairPass (col : ℕ) (act : Code) : Code := seqs [
  block [.nconst 11 0, .nadd 14 6 2, .nadd 16 9 2],
  whileN 11 5 (seqs [
    block [.nconst 12 0, .nadd 15 6 2],
    whileN 12 5 (seqs [
      nl 20 16,
      iteN 2 20 (seqs [
        block [.nadd 17 14 col, .nload 20 17, .nadd 17 15 col, .nload 21 17],
        iteN 20 21 act (iteN 21 20 act skip)]) skip,
      block [.nadd 12 12 3, .nadd 15 15 4, .nadd 16 16 3]]),
    block [.nadd 11 11 3, .nadd 14 14 4]])]

/-- record `E` as the best element so far -/
def takeBest : Code := block [.nadd 26 13 2, .radd 3 2 0, .radd 4 5 0]

/-- one scan over the elements -/
def scan : Code := seqs [
  block [.nconst 25 0, .nconst 13 0],
  whileN 13 4 (seqs [
    ins (.rconst 2 0),
    pairPass 13 (ins (.radd 2 2 1)),
    iteR 0 2 (seqs [
      block [.nadd 17 10 13, .rload 5 17],
      iteN 25 3 (seqs [takeBest, nc 25 1])
        (seqs [block [.rmul 6 5 3, .rmul 7 4 2], iteR 6 7 takeBest skip])]) skip,
    na 13 13 3])]

/-- the greedy loop -/
def greedy : Code := seqs [
  nc 24 0,
  whileN 24 3 (seqs [
    scan,
    iteN 25 3 (nc 24 1) (seqs [block [.nadd 17 8 26, .nstore 17 3], pairPass 26 (nst 16 2)])])]

/-- the epilogue: write the chosen flags to cells `0, …, m - 1` -/
def epi : Code := seqs [
  nc 13 29,
  whileN 13 4 (block [.nadd 17 8 13, .nload 20 17, .nstore 13 20, .nadd 13 13 3]),
  block [.nadd 17 8 3, .nadd 18 17 17, .nload 20 8, .nstore 18 20, .nadd 1 8 3],
  block ((List.range' 2 27).reverse.flatMap (fun c => [.nconst c (c - 1), .nadd c c 1, .nload c c])),
  block [.nadd 0 1 1, .nload 0 0, .nload 1 1]]

def prog : Code := seqs [pro1, pro2, pro3, pro4, pro5, firstP, uncP, greedy, epi]

/-- the program -/
def P : Program := compile 2 3 0 prog

end IC61P



/-! # The program for Corollary 3.3

Index cells: 0 `m`, 1 `k` (input), 2 `Z0`, 3 `Z1`, 4 `m`, 5 `k`, 6 `B` (copy of the real input),
7 `UB` (orthogonal vectors), 8 `OB = 40 + 2m` (output flags), 9 `RR` (residual), 10 `cnt`,
11 `UB + cnt·m`, 12 `X0 = B + m`, 13 `Xi`, 14 loop counter, 16 `j`, 17 `UB + j·m`, 18 `t`,
19, 20 addresses, 21, 22 vector operands, 23 nonzero flag, 24 `JB = 40`, 25 `PB = 40 + m`,
26 round, 27 best, 28 found, 29 scan index, 30, 31 temporaries, 32 `T = m + (k+1)m`, 33 `k + 1`.
Real cells: 0 (=0), 1 (=1), 2 dot accumulator, 3, 4, 5 (coefficient), 6, 7 temporaries,
8 best weight, 9 candidate weight; weights at `R[B + e]`, `xᵢ` at `R[B + m + i·m]`. -/

namespace IC33P
open IdentifyControl ICRAM Code IC61P

/-- `R[2] := Σ_t R[N21 + t] · R[N22 + t]` -/
def dotC : Code := seqs [block [.rconst 2 0, .nconst 18 0],
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 6 6 7,
    .radd 2 2 6, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N21 + t] - R[5] · R[N22 + t]` -/
def axpyC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 19, .rload 7 20, .rmul 7 5 7,
    .rsub 6 6 7, .rstore 19 6, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N22 + t] - R[N12 + t]` -/
def diffC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 22 18, .nadd 20 12 18, .rload 6 19, .rload 7 20, .rsub 6 6 7,
    .nadd 19 21 18, .rstore 19 6, .nadd 18 18 3])]

/-- `R[N21 + t] := 0` -/
def zeroC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .rstore 19 0, .nadd 18 18 3])]

/-- `R[N21 + t] := R[N22 + t]` -/
def copyC : Code := seqs [nc 18 0,
  whileN 18 4 (block [.nadd 19 21 18, .nadd 20 22 18, .rload 6 20, .rstore 19 6, .nadd 18 18 3])]

/-- `N23 := 1` iff some `R[N9 + t] ≠ 0` -/
def testC : Code := seqs [block [.nconst 23 0, .nconst 18 0],
  whileN 18 4 (seqs [block [.nadd 19 9 18, .rload 6 19],
    iteR 6 0 (nc 23 1) (iteR 0 6 (nc 23 1) skip), na 18 18 3])]

/-- one Gram–Schmidt reduction of the residual `RR` against `U_j` -/
def redBody : Code := seqs [
  block [.nadd 21 9 2, .nadd 22 17 2], dotC, block [.radd 3 2 0, .nadd 21 17 2], dotC,
  block [.rdiv 5 3 2, .nadd 21 9 2], axpyC, block [.nadd 16 16 3, .nadd 17 17 4]]

/-- reduce the residual against `U_0, …, U_{cnt-1}` -/
def reduceC : Code := seqs [block [.nconst 16 0, .nadd 17 7 2], whileN 16 10 redBody]

/-- append the residual as `U_cnt` -/
def appendC : Code := seqs [block [.nadd 21 11 2, .nadd 22 9 2], copyC,
  block [.nadd 10 10 3, .nadd 11 11 4]]

def dBody : Code := seqs [block [.nadd 21 9 2, .nadd 22 13 2], diffC, reduceC, testC,
  iteN 2 23 appendC skip, block [.nadd 13 13 4, .nadd 14 14 3]]

/-- scan for the unprocessed element of maximum weight -/
def scanBody : Code := seqs [block [.nadd 30 25 29, .nload 31 30],
  iteN 31 3 (seqs [block [.nadd 30 6 29, .rload 9 30],
    iteN 28 3 (block [.nadd 27 29 2, .radd 8 9 0, .nconst 28 1])
      (iteR 8 9 (block [.nadd 27 29 2, .radd 8 9 0]) skip)]) skip,
  na 29 29 3]

def gBody : Code := seqs [
  block [.nconst 28 0, .nconst 29 0], whileN 29 4 scanBody,
  block [.nadd 30 25 27, .nstore 30 3],
  iteR 0 8 (seqs [block [.nadd 21 9 2], zeroC, block [.nadd 19 9 27, .rstore 19 1],
    reduceC, testC, iteN 2 23 (seqs [appendC, block [.nadd 30 24 27, .nstore 30 3]]) skip]) skip,
  na 26 26 3]

def outBody : Code := seqs [block [.nadd 30 24 14, .nload 31 30],
  iteN 31 3 (block [.nadd 30 8 14, .nstore 30 3]) skip, na 14 14 3]

def pro : Code := seqs [
  block [.nconst 3 1, .nadd 4 0 2, .nadd 5 1 2, .nadd 32 4 2, .nadd 33 5 3, .nconst 14 0],
  whileN 14 33 (block [.nadd 32 32 4, .nadd 14 14 3]),
  block [.nconst 20 16, .nadd 6 32 20, .nconst 14 0],
  whileN 14 32 (block [.nadd 19 6 14, .rload 0 14, .rstore 19 0, .nadd 14 14 3]),
  block [.rconst 0 0, .rconst 1 1, .nadd 7 6 32, .nadd 9 7 2, .nadd 33 4 5, .nconst 14 0],
  whileN 14 33 (block [.nadd 9 9 4, .nadd 14 14 3]),
  block [.nconst 8 40, .nadd 8 8 4, .nadd 8 8 4, .nconst 24 40, .nadd 25 24 4, .nadd 12 6 4,
    .nconst 10 0, .nadd 11 7 2, .nadd 13 12 4, .nconst 14 0]]

def prog : Code := seqs [pro, whileN 14 5 dBody,
  block [.nconst 26 0], whileN 26 4 gBody,
  block [.nconst 14 0], whileN 14 4 outBody, epi]

def P : Program := compile 2 3 0 prog

end IC33P



/-! # The program for Corollary 4.2

Input: `N[0] = n`, `N[1] = m`, `N[2] = s`, `N[3] = t`, `N[4 + e] = tail e`, `N[4 + m + e] = head e`;
`R[e] = w_e`.

Prologue: `N[1] := A = 64 (m + n)`, the cells `0, 2, …, 46` are saved at `A, A + 1, …, A + 45`,
`m + n` is recounted, and the arcs are copied to `TB = Q + 4`, `HB = TB + m` (`Q = A + 46`).

Index cells afterwards: 2 `Z0`, 3 `Z1`, 4 `d = n`, 5 `n`, 6 `WB = m + 16` (weights, real),
7 `UB = WB + m` (orthogonal vectors, real), 8 `OB` (output flags), 9 `RR = UB + m·n` (residual,
real), 10 `cnt`, 11 slot pointer, 13 `m`, 14 loop counter, 15 `s`, 16–23 vector primitives,
24 `JB` (chosen flags), 25 `PB` (processed flags), 26–31 greedy, 32 `t`, 33 `TB`, 34 `HB`,
35 `RMB = TB + 2m` (reachability matrix, `n × n`), 36 `DB = RMB + n·n` (flags of `D`),
37–46 temporaries. -/

namespace IC42P
open IdentifyControl ICRAM Code IC61P IC33P

/-- prologue, part 1: spill the cells `0, 2, …, 46` -/
def spillL : List Instr :=
  (List.range' 2 45).flatMap (fun c => [.nadd 1 1 0, .nstore 1 c])

def pro1 : List Instr :=
  [.nadd 1 1 0, .nadd 1 1 1, .nadd 1 1 1, .nadd 1 1 1, .nadd 1 1 1, .nadd 1 1 1, .nadd 1 1 1,
    .nstore 1 0, .nconst 0 1] ++ spillL ++ [.nconst 2 0, .nconst 3 1, .nconst 4 45, .nsub 1 1 4]

/-- prologue, part 2: recount `m + n` -/
def pro2 : Code := seqs [block [.nconst 5 0, .nconst 6 0, .nconst 7 64],
  whileN 6 1 (block [.nadd 6 6 7, .nadd 5 5 3])]

/-- prologue, part 3: `n, m, s, t` and the bases -/
def pro3 : List Instr :=
  [.nload 12 1, .nsub 13 5 12, .nadd 5 12 2, .nadd 4 12 2, .nadd 37 1 3, .nload 15 37,
    .nadd 37 37 3, .nload 32 37, .nconst 37 46, .nadd 38 1 37, .nconst 37 4, .nadd 33 38 37,
    .nadd 34 33 13, .nadd 39 34 13, .nconst 40 47, .nconst 41 4, .nadd 41 41 13,
    .nadd 41 41 13, .nconst 14 4]

/-- copy of the input cell `c` to `Q + c` -/
def cpBody : Code := seqs [
  iteN 14 40 (block [.nadd 42 1 14, .nsub 42 42 3, .nload 43 42]) (block [.nload 43 14]),
  block [.nadd 42 38 14, .nstore 42 43, .nadd 14 14 3]]

/-- prologue, part 4: the weights and the remaining bases -/
def pro4 : Code := seqs [
  block [.nconst 41 16, .nadd 6 13 41, .nconst 14 0],
  whileN 14 13 (block [.rload 0 14, .nadd 19 6 14, .rstore 19 0, .nadd 14 14 3]),
  block [.rconst 0 0, .rconst 1 1, .nadd 7 6 13, .nadd 9 7 2, .nconst 14 0],
  whileN 14 13 (block [.nadd 9 9 4, .nadd 14 14 3]),
  block [.nadd 35 39 2, .nadd 36 35 2, .nconst 14 0],
  whileN 14 5 (block [.nadd 36 36 5, .nadd 14 14 3]),
  block [.nadd 24 36 13, .nadd 25 24 13, .nadd 8 25 13]]

def pro : Code := seqs [block pro1, pro2, seqs [block pro3, whileN 14 41 cpBody], pro4]

/-- reachability matrix: zero, diagonal -/
def rinit : Code := seqs [
  block [.nadd 37 35 2],
  whileN 37 36 (block [.nstore 37 2, .nadd 37 37 3]),
  block [.nadd 37 35 2, .nadd 41 5 3, .nconst 14 0],
  whileN 14 5 (block [.nstore 37 3, .nadd 37 37 41, .nadd 14 14 3])]

/-- row `u` (pointer 45): if `RM[u][tl]` then `RM[u][hd] := 1` -/
def rowBody : Code := seqs [
  block [.nadd 42 45 43, .nload 46 42],
  iteN 2 46 (block [.nadd 42 45 44, .nstore 42 3]) skip,
  block [.nadd 45 45 5, .nadd 28 28 3]]

/-- arc `e` (cell 27) relaxes every row -/
def arcBody : Code := seqs [
  block [.nadd 42 33 27, .nload 43 42, .nadd 42 34 27, .nload 44 42, .nconst 28 0, .nadd 45 35 2],
  whileN 28 5 rowBody,
  na 27 27 3]

/-- `n` rounds of relaxation -/
def rounds : Code := seqs [
  block [.nconst 26 0],
  whileN 26 5 (seqs [block [.nconst 27 0], whileN 27 13 arcBody, na 26 26 3])]

/-- `N[out] := RMB + N[x] · n` -/
def mulRow (x out : ℕ) : Code := seqs [
  block [.nadd out 35 2, .nconst 30 0],
  whileN 30 x (block [.nadd out out 5, .nadd 30 30 3])]

/-- the flag of `D` for arc `e` (cell 27) -/
def dBody : Code := seqs [
  block [.nadd 42 33 27, .nload 43 42, .nadd 42 34 27, .nload 44 42],
  mulRow 44 45,
  block [.nadd 42 37 43, .nload 39 42, .nadd 42 45 32, .nload 40 42, .nadd 42 45 43, .nload 41 42,
    .nadd 42 36 27],
  iteN 2 38 (iteN 2 41 (nst 42 3) (iteN 2 39 (iteN 2 40 (nst 42 3) (nst 42 2)) (nst 42 2)))
    (nst 42 2),
  na 27 27 3]

def dphase : Code := seqs [
  mulRow 15 37,
  block [.nadd 42 37 32, .nload 38 42, .nconst 27 0],
  whileN 27 13 dBody]

/-- clear the chosen and processed flags -/
def ginit : Code := seqs [
  block [.nconst 14 0],
  whileN 14 13 (block [.nadd 30 24 14, .nstore 30 2, .nadd 30 25 14, .nstore 30 2, .nadd 14 14 3]),
  block [.nconst 10 0, .nadd 11 7 2, .nconst 26 0]]

/-- the residual `χ_head − χ_tail` of the best arc (cell 27) -/
def incL : List Instr :=
  [.nadd 30 33 27, .nload 31 30, .nadd 30 34 27, .nload 37 30, .nadd 19 9 37, .rload 6 19,
    .radd 6 6 1, .rstore 19 6, .nadd 19 9 31, .rload 6 19, .rsub 6 6 1, .rstore 19 6]

def tryArc : Code := seqs [block [.nadd 21 9 2], zeroC, block incL, reduceC, testC,
  iteN 2 23 (seqs [appendC, block [.nadd 30 24 27, .nstore 30 3]]) skip]

def gBody : Code := seqs [
  block [.nconst 28 0, .nconst 29 0], whileN 29 13 scanBody,
  block [.nadd 30 25 27, .nstore 30 3],
  iteR 0 8 (seqs [block [.nadd 30 36 27, .nload 31 30], iteN 2 31 tryArc skip]) skip,
  na 26 26 3]

def outBody : Code := seqs [
  block [.nadd 30 24 14, .nload 31 30, .nadd 37 8 14],
  iteN 2 31 (nst 37 2) (seqs [block [.nadd 30 36 14, .nload 31 30],
    iteN 2 31 (nst 37 3) (seqs [block [.nadd 30 6 14, .rload 9 30],
      iteR 9 0 (nst 37 3) (nst 37 2)])]),
  na 14 14 3]

def prog : Code := seqs [pro, rinit, rounds, dphase, ginit, whileN 26 13 gBody,
  block [.nconst 14 0], whileN 14 13 outBody, block [.nadd 4 13 2], epi]

def P : Program := compile 2 3 0 prog

/-- phase A: prologue, reachability matrix, flags of `D` -/
def progA : Code := seqs [pro, rinit, rounds, dphase]

/-- phase B: greedy basis and output -/
def progB : Code := seqs [ginit, whileN 26 13 gBody, block [.nconst 14 0], whileN 14 13 outBody,
  block [.nadd 4 13 2], epi]

/-- the program of Corollary 4.2 -/
def P42 : Program := compile 2 3 0 (seq progA progB)

section
variable (n m A : ℕ)
abbrev RMBa : ℕ := A + 50 + m + m
abbrev DBa : ℕ := RMBa m A + n * n
abbrev JBa : ℕ := DBa n m A + m
abbrev PBa : ℕ := JBa n m A + m
abbrev OBa : ℕ := PBa n m A + m
abbrev RRa : ℕ := m + 16 + m + m * n
end

/-- the layout after the prologue -/
structure Lay (n m A sv tv : ℕ) (tl hd : ℕ → ℕ) (w : ℕ → ℝ) (s : Mem) : Prop where
  ha : A = 64 * (m + n)
  hn : 1 ≤ n
  z0 : s.N 2 = 0
  z1 : s.N 3 = 1
  d4 : s.N 4 = n
  n5 : s.N 5 = n
  wb : s.N 6 = m + 16
  ub : s.N 7 = m + 16 + m
  ob : s.N 8 = OBa n m A
  rr : s.N 9 = RRa n m
  m13 : s.N 13 = m
  s15 : s.N 15 = sv
  jb : s.N 24 = JBa n m A
  pb : s.N 25 = PBa n m A
  t32 : s.N 32 = tv
  tb : s.N 33 = A + 50
  hb : s.N 34 = A + 50 + m
  rmb : s.N 35 = RMBa m A
  db : s.N 36 = DBa n m A
  r0 : s.R 0 = 0
  r1 : s.R 1 = 1
  wt : ∀ e < m, s.R (m + 16 + e) = w e
  tl : ∀ e < m, s.N (A + 50 + e) = tl e
  hd : ∀ e < m, s.N (A + 50 + m + e) = hd e


end IC42P


