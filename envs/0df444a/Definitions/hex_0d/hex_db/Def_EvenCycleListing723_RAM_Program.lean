-- Prove2me | Definitions.hex_0d.hex_db.Def_EvenCycleListing723_RAM_Program
-- name    : EvenCycleListing723_RAM_Program
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:21:24.524321+00:00
-- url     : https://prove2.me/theorems/0ddbe805-5f8a-543e-bf27-d24869ded241
-- title:
--   The light-language program listing all 2k-cycles
-- statement:
--   The 22 procedures of the listing algorithm of Section 3: bit and coloring-family tables, adjacency arrays with swap deletion, max-degree root selection, layered breadth-first search to depth $k$, color-coding layers, backward pruning, out-lists, recursive depth-first search, duplicate suppression by the first coloring that finds a cycle, and canonical output.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_88.hex_0c.Def_EvenCycleListing723_RAM_Layout

set_option autoImplicit false

/-!
# The listing program in the light language

Arrays (interleaved, array `r` index `i` at cell `1 + n² + r + 20 i`):
 0 adjArr[v*n+i]   1 pos[v*n+w]   2 len[v]   3 alive[v]   4 mark[v]   5 Q[idx]
 6 layp[v]  7 surv[v]  8 outArr[v*n+j]  9 outLen[v]  10 bits[v*L+b]  11 colT[ci*n+v]
 12 path[i]  13 scal  14 outB  15 dig  16 par  17 half
scal: 0 L, 1 NF, 2 cnt, 6 ci (family enumeration counter). Arrays 5 (Q) unused.
-/

namespace ECL
open Light

section prog
variable (kk : ℕ)

/-- number of colors s = 2k-1 -/
def sC : ℕ := 2 * kk - 1
/-- number of digits of a family index: s-1 bit positions and 2^(s-1) values of g -/
def nDig : ℕ := (sC kk - 1) + 2 ^ (sC kk - 1)

-- procedure numbers
def pInitL : ℕ := 1
def pInitBits : ℕ := 2
def pInitFam : ℕ := 3
def pEnum : ℕ := 4
def pInitAdj : ℕ := 5
def pFindRoot : ℕ := 6
def pRounds : ℕ := 7
def pProcess : ℕ := 8
def pBfs : ℕ := 9
def pExpand : ℕ := 10
def pOneCol : ℕ := 11
def pDelete : ℕ := 12
def pAssign : ℕ := 13
def pPrune : ℕ := 14
def pClearBall : ℕ := 15
def pBuildOut : ℕ := 16
def pRunDfs : ℕ := 17
def pClearCol : ℕ := 18
def pDfs : ℕ := 19
def pComplete : ℕ := 20
def pEmit : ℕ := 21

/-- 0: main. -/
def mainB : Stmt :=
  .call pInitL [C 0] 0 ;; .call pInitBits [C 0] 0 ;; .call pInitFam [C 0] 0 ;; .call pInitAdj [C 0] 0 ;;
  .call pRounds [C 0] 0 ;;
  .set 1 (rdE 13 (C 2)) ;;
  wr 14 (C 0) (V 1) ;;
  .set 2 (A 14 (C 0)) ;;
  .set 3 (C 1 +' V 1 *' C (2 * kk)) ;;
  .store (C 0) (V 2) ;; .store (C 1) (V 3) ;; .store (C 2) (C 20) ;;
  .set 0 (C 0 -' C 1)

/-- 1: L := least L with 2^L ≥ n; NF := L^(s-1) * s^(2^(s-1)). locals 1 L, 2 p, 3 NF, 4 i -/
def initLB : Stmt :=
  .set 1 (C 0) ;; .set 2 (C 1) ;;
  .while (V 2 <' nE) (.set 2 (V 2 *' C 2) ;; .set 1 (V 1 +' C 1)) ;;
  wr 13 (C 0) (V 1) ;;
  .set 3 (C 1) ;;
  forL 4 (C 0) (C (sC kk - 1)) (.set 3 (V 3 *' V 1)) ;;
  forL 4 (C 0) (C (2 ^ (sC kk - 1))) (.set 3 (V 3 *' C (sC kk))) ;;
  wr 13 (C 1) (V 3)

/-- 2: parity/half tables and the bit table bits[v*L+b] = bit b of v.
locals 1 v, 2 b, 3 L, 4 v-1, 5 b-1 -/
def initBitsB : Stmt :=
  .set 3 (rdE 13 (C 0)) ;;
  forL 1 (C 1) nE (
    .set 4 (V 1 -' C 1) ;;
    wr 16 (V 1) (C 1 -' rdE 16 (V 4)) ;;
    wr 17 (V 1) (rdE 17 (V 4) +' rdE 16 (V 4))) ;;
  forL 1 (C 0) nE (
    .ite (C 0 <' V 3) (wr 10 (V 1 *' V 3) (rdE 16 (V 1))) .skip ;;
    forL 2 (C 1) (V 3) (
      .set 5 (V 2 -' C 1) ;;
      wr 10 (V 1 *' V 3 +' V 2) (rdE 10 (rdE 17 (V 1) *' V 3 +' V 5))))

/-- 3: family enumeration driver. -/
def initFamB : Stmt :=
  wr 13 (C 6) (C 0) ;; .call pEnum [C 0, C 0] 0

/-- 4: enum(j). locals 1 j, 2 d, 3 base, 4 v, 5 key, 6 i, 7 pw, 8 ci, 9 L -/
def enumB : Stmt :=
  .ite (V 1 =' C (nDig kk))
    (.set 8 (rdE 13 (C 6)) ;; .set 9 (rdE 13 (C 0)) ;;
     forL 4 (C 0) nE (
       .set 5 (C 0) ;; .set 7 (C 1) ;;
       forL 6 (C 0) (C (sC kk - 1)) (
         .set 5 (V 5 +' rdE 10 (V 4 *' V 9 +' rdE 15 (V 6)) *' V 7) ;;
         .set 7 (V 7 *' C 2)) ;;
       wr 11 (V 8 *' nE +' V 4) (rdE 15 (C (sC kk - 1) +' V 5))) ;;
     wr 13 (C 6) (V 8 +' C 1))
    (.set 9 (rdE 13 (C 0)) ;;
     .ite (V 1 <' C (sC kk - 1)) (.set 3 (V 9)) (.set 3 (C (sC kk))) ;;
     forL 2 (C 0) (V 3) (wr 15 (V 1) (V 2) ;; .call pEnum [C 0, V 1 +' C 1] 0))

/-- 5: adjacency arrays. locals 1 v, 2 w, 3 l -/
def initAdjB : Stmt :=
  forL 1 (C 0) nE (
    wr 3 (V 1) (C 1) ;; .set 3 (C 0) ;;
    forL 2 (C 0) nE (
      .ite (adjE (V 1) (V 2) =' C 1)
        (wr 0 (V 1 *' nE +' V 3) (V 2) ;; wr 1 (V 1 *' nE +' V 2) (V 3) ;; .set 3 (V 3 +' C 1))
        .skip) ;;
    wr 2 (V 1) (V 3))

/-- 6: findRoot: first alive vertex of maximum degree ≥ 2, or n. locals 0 best, 1 bd, 2 v -/
def findRootB : Stmt :=
  .set 0 nE ;; .set 1 (C 1) ;;
  forL 2 (C 0) nE (
    .ite (rdE 3 (V 2) =' C 1)
      (.ite (V 1 <' rdE 2 (V 2)) (.set 0 (V 2) ;; .set 1 (rdE 2 (V 2))) .skip)
      .skip)

/-- 7: the rounds. locals 1 go, 2 u -/
def roundsB : Stmt :=
  .set 1 (C 1) ;;
  .while (V 1 =' C 1) (
    .call pFindRoot [C 0] 2 ;;
    .ite (V 2 <' nE) (.call pProcess [C 0, V 2] 0 ;; .call pDelete [C 0, V 2] 0) (.set 1 (C 0)))

/-- 8: processRoot(u). locals 1 u, 2 ci, 3 NF -/
def processB : Stmt :=
  .call pBfs [C 0, V 1] 0 ;;
  wr 12 (C 0) (V 1) ;;
  .set 3 (rdE 13 (C 1)) ;;
  forL 2 (C 0) (V 3) (.call pOneCol [C 0, V 1, V 2] 0) ;;
  .call pClearBall [C 0] 0

/-- 9: bfs(u): marks mark[y] = dist(u,y)+1 on the ball of radius k, layer by layer.
locals 1 u, 2 d, 3 v, 4 i, 5 y -/
def bfsB : Stmt :=
  wr 4 (V 1) (C 1) ;;
  forL 2 (C 0) (C kk) (
    forL 3 (C 0) nE (
      .ite (rdE 4 (V 3) =' V 2 +' C 1)
        (forL 4 (C 0) (rdE 2 (V 3)) (
          .set 5 (rdE 0 (V 3 *' nE +' V 4)) ;;
          .ite (rdE 4 (V 5) =' C 0) (wr 4 (V 5) (V 2 +' C 2)) .skip))
        .skip))

/-- 10: unused. -/
def expandB : Stmt := .skip

/-- 11: oneColoring(u, ci). -/
def oneColB : Stmt :=
  .call pAssign [C 0, V 1, V 2] 0 ;; .call pPrune [C 0] 0 ;; .call pBuildOut [C 0] 0 ;;
  .call pRunDfs [C 0, V 2] 0 ;; .call pClearCol [C 0] 0

/-- 12: deleteRoot(u). locals 1 u, 2 w, 3 i, 4 last, 5 lw -/
def deleteB : Stmt :=
  wr 3 (V 1) (C 0) ;;
  forL 2 (C 0) nE (
    .ite (adjE (V 1) (V 2) =' C 1)
      (.ite (rdE 3 (V 2) =' C 1)
        (.set 3 (rdE 1 (V 2 *' nE +' V 1)) ;;
         .set 5 (rdE 2 (V 2) -' C 1) ;;
         .set 4 (rdE 0 (V 2 *' nE +' V 5)) ;;
         wr 0 (V 2 *' nE +' V 3) (V 4) ;;
         wr 1 (V 2 *' nE +' V 4) (V 3) ;;
         wr 2 (V 2) (V 5))
        .skip)
      .skip)

/-- 13: assign(u, ci): layer values layp = color+1 for valid vertices; surv for the last layer.
locals 1 u, 2 ci, 3 y, 4 c -/
def assignB : Stmt :=
  forL 3 (C 0) nE (
    .ite (rdE 4 (V 3) =' C 0) .skip
      (.ite (V 3 =' V 1) .skip
        (.set 4 (rdE 11 (V 2 *' nE +' V 3)) ;;
         .ite (V 4 =' C 0)
           (.ite (adjE (V 1) (V 3) =' C 1) (wr 6 (V 3) (C 1)) .skip)
           (.ite (V 4 =' C (sC kk - 1))
             (.ite (adjE (V 1) (V 3) =' C 1) (wr 6 (V 3) (C (sC kk)) ;; wr 7 (V 3) (C 1)) .skip)
             (wr 6 (V 3) (V 4 +' C 1))))))

/-- 14: prune: pass i marks surviving vertices of layp = s-1-i; only vertices of the ball of radius
k-1 have their adjacency scanned. locals 1 i, 2 x, 3 j, 4 y, 5 lx, 6 ly, 7 mx -/
def pruneB : Stmt :=
  forL 1 (C 0) (C (sC kk - 1)) (
    forL 2 (C 0) nE (
      .set 7 (rdE 4 (V 2)) ;;
      .ite (C 0 <' V 7)
        (.ite (V 7 <' C (kk + 1))
          (.set 5 (rdE 6 (V 2)) ;;
           forL 3 (C 0) (rdE 2 (V 2)) (
             .set 4 (rdE 0 (V 2 *' nE +' V 3)) ;; .set 6 (rdE 6 (V 4)) ;;
             .ite (V 5 +' V 1 =' C (sC kk - 1))
               (.ite (V 6 +' V 1 =' C (sC kk))
                 (.ite (rdE 7 (V 4) =' C 1) (wr 7 (V 2) (C 1)) .skip) .skip) .skip ;;
             .ite (V 6 +' V 1 =' C (sC kk - 1))
               (.ite (V 5 +' V 1 =' C (sC kk))
                 (.ite (rdE 7 (V 2) =' C 1) (wr 7 (V 4) (C 1)) .skip) .skip) .skip))
          .skip)
        .skip))

/-- 15: clearBall: all marks back to 0. locals 1 v -/
def clearBallB : Stmt :=
  forL 1 (C 0) nE (wr 4 (V 1) (C 0))

/-- 16: buildOut: out-lists of the surviving layered graph.
locals 1 x, 2 j, 3 y, 4 lx, 5 ly, 6 t, 7 mx -/
def buildOutB : Stmt :=
  forL 1 (C 0) nE (
    .set 7 (rdE 4 (V 1)) ;;
    .ite (C 0 <' V 7)
      (.ite (V 7 <' C (kk + 1))
        (.ite (rdE 7 (V 1) =' C 1)
          (.set 4 (rdE 6 (V 1)) ;;
           forL 2 (C 0) (rdE 2 (V 1)) (
             .set 3 (rdE 0 (V 1 *' nE +' V 2)) ;;
             .ite (rdE 7 (V 3) =' C 1)
               (.set 5 (rdE 6 (V 3)) ;;
                .ite (V 5 =' V 4 +' C 1)
                  (.set 6 (rdE 9 (V 1)) ;; wr 8 (V 1 *' nE +' V 6) (V 3) ;; wr 9 (V 1) (V 6 +' C 1))
                  .skip ;;
                .ite (V 4 =' V 5 +' C 1)
                  (.ite (rdE 4 (V 3) =' C (kk + 1))
                    (.set 6 (rdE 9 (V 3)) ;; wr 8 (V 3 *' nE +' V 6) (V 1) ;; wr 9 (V 3) (V 6 +' C 1))
                    .skip)
                  .skip)
               .skip))
          .skip)
        .skip)
      .skip)

/-- 17: runDfs(ci). locals 1 ci, 2 x -/
def runDfsB : Stmt :=
  forL 2 (C 0) nE (
    .ite (rdE 6 (V 2) =' C 1)
      (.ite (rdE 7 (V 2) =' C 1) (.call pDfs [C 0, C 1, V 2, V 1] 0) .skip)
      .skip)

/-- 18: clearColoring. locals 1 v -/
def clearColB : Stmt :=
  forL 1 (C 0) nE (wr 6 (V 1) (C 0) ;; wr 7 (V 1) (C 0) ;; wr 9 (V 1) (C 0))

/-- 19: dfs(i, x, ci). locals 1 i, 2 x, 3 ci, 4 j -/
def dfsB : Stmt :=
  wr 12 (V 1) (V 2) ;;
  .ite (V 1 =' C (sC kk))
    (.call pComplete [C 0, V 3] 0)
    (forL 4 (C 0) (rdE 9 (V 2)) (.call pDfs [C 0, V 1 +' C 1, rdE 8 (V 2 *' nE +' V 4), V 3] 0))

/-- 20: complete(ci): emit iff no earlier coloring makes the path colorful (either direction).
locals 1 ci, 2 first, 3 c', 4 fw, 5 bw, 6 j, 7 col -/
def completeB : Stmt :=
  .set 2 (C 1) ;;
  forL 3 (C 0) (V 1) (
    .set 4 (C 1) ;; .set 5 (C 1) ;;
    forL 6 (C 1) (C (sC kk + 1)) (
      .set 7 (rdE 11 (V 3 *' nE +' rdE 12 (V 6))) ;;
      .ite (V 7 +' C 1 =' V 6) .skip (.set 4 (C 0)) ;;
      .ite (V 7 +' V 6 =' C (sC kk)) .skip (.set 5 (C 0))) ;;
    .ite (V 4 =' C 1) (.set 2 (C 0)) .skip ;;
    .ite (V 5 =' C 1) (.set 2 (C 0)) .skip) ;;
  .ite (V 2 =' C 1) (.call pEmit [C 0] 0) .skip

/-- 21: emit the canonical form of path[0..2k). locals 1 p, 2 i, 3 dir, 4 cnt, 5 base, 6 pos, 7 nx, 8 pv -/
def emitB : Stmt :=
  .set 1 (C 0) ;;
  forL 2 (C 1) (C (2 * kk)) (.ite (rdE 12 (V 2) <' rdE 12 (V 1)) (.set 1 (V 2)) .skip) ;;
  .set 7 (V 1 +' C 1) ;; .ite (V 7 =' C (2 * kk)) (.set 7 (C 0)) .skip ;;
  .ite (V 1 =' C 0) (.set 8 (C (2 * kk - 1))) (.set 8 (V 1 -' C 1)) ;;
  .set 3 (C 0) ;; .ite (rdE 12 (V 7) <' rdE 12 (V 8)) (.set 3 (C 1)) .skip ;;
  .set 4 (rdE 13 (C 2)) ;;
  .set 5 (C 1 +' V 4 *' C (2 * kk)) ;;
  .set 6 (V 1) ;;
  forL 2 (C 0) (C (2 * kk)) (
    wr 14 (V 5 +' V 2) (rdE 12 (V 6)) ;;
    .ite (V 3 =' C 1)
      (.set 6 (V 6 +' C 1) ;; .ite (V 6 =' C (2 * kk)) (.set 6 (C 0)) .skip)
      (.ite (V 6 =' C 0) (.set 6 (C (2 * kk - 1))) (.set 6 (V 6 -' C 1)))) ;;
  wr 13 (C 2) (V 4 +' C 1)

/-- The whole program. -/
def prog : Program :=
  [mainB kk, initLB kk, initBitsB, initFamB, enumB kk, initAdjB, findRootB, roundsB, processB, bfsB kk,
   expandB, oneColB, deleteB, assignB kk, pruneB kk, clearBallB, buildOutB kk, runDfsB, clearColB,
   dfsB kk, completeB kk, emitB kk]

end prog
end ECL


