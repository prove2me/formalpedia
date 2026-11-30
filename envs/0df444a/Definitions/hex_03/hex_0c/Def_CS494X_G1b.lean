-- Prove2me | Definitions.hex_03.hex_0c.Def_CS494X_G1b
-- name    : CS494X_G1b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:41:42.917651+00:00
-- url     : https://prove2.me/theorems/030cfda3-624c-5bb1-9ce6-62e89de7cb4f
-- title:
--   Catalytic sorting machine library, part G1b
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_ca.hex_68.Def_CS494X_G1

set_option maxHeartbeats 4000000


section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
structure SV where
  n : ℕ
  b : ℕ
  L : ℕ
  W : ℕ
  M : ℕ
  lW : ℕ
  ln : ℕ
  llK : ℕ
  K2h : ℕ
  K : ℕ
  L1 : ℕ
  c0 : ℕ
  lq : ℕ
  q2 : ℕ
  lW1 : ℕ
  flg : ℕ
  sb : ℕ
  fs : ℕ
  lx : ℕ
  g : ℕ
  Q : ℕ
  X : ℕ
  lN : ℕ
  MW : ℕ
  K2 : ℕ
  F : ℕ
  D19 : ℕ
  D : ℕ
  LS1 : ℕ
  LS2 : ℕ
  LS : ℕ
  sz : ℕ
  N : ℕ
  P : ℕ
  nb : ℕ
  NP : ℕ
  sz2 : ℕ
  r1 : ℕ
  XMW : ℕ
  NXM : ℕ
  r2 : ℕ
  NPP : ℕ
  NP2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  M2 : ℕ
  NM2 : ℕ
  r7 : ℕ
  NG : ℕ
  NG2 : ℕ
  HPL : ℕ
  D1 : ℕ
  HP : ℕ
  deriving Inhabited
def msOf (v : SV) : List Mc := [
  .ldc 50 16, .mul 5 0 50 v.W, .log 6 5 v.lW, .log 43 1 v.ln, .log 7 43 v.llK,
  .op1 (.shr 7 7) v.K2h, .op1 (.shr 7 7) v.K, .op1 (.copy 44 43) v.ln, .op1 (.inc 44) v.L1,
  .c0 v.c0, .lq v.lq, .op1 (.copy 48 9) v.lq, .op1 (.shl 48 48) v.q2, .op1 (.copy 49 6) v.lW,
  .op1 (.inc 49) v.lW1, .op1 (.lt 43 48 49) v.flg, .op1 (.sub 50 49 48) v.sb, .mul 51 43 50 v.fs,
  .op1 (.add 10 48 51) v.lx, .pow 11 8 v.g, .pow 12 9 v.Q, .pow 13 10 v.X, .cs 14 8 7 v.lN,
  .pow 15 49 v.MW, .op1 (.copy 31 7) v.K, .op1 (.shl 31 31) v.K2, .pow 35 31 v.F, .ldc 50 19,
  .mul 30 35 50 v.D19, .op1 (.copy 16 30) v.D19, .op1 (.inc 16) v.D, .op1 (.copy 19 49) v.lW1,
  .op1 (.add 17 14 8) v.LS1, .ldc 50 5, .op1 (.add 17 17 50) v.LS2, .op1 (.add 17 17 10) v.LS,
  .pow 21 17 v.sz, .pow 33 14 v.N, .mul 34 12 12 v.P, .mul 20 1 2 v.nb, .mul 52 33 11 v.NP,
  .op1 (.copy 23 21) v.sz, .op1 (.shl 23 23) v.sz2, .op1 (.shl 23 23) v.r1, .mul 50 13 15 v.XMW,
  .mul 51 52 50 v.NXM, .op1 (.add 24 23 51) v.r2, .mul 51 52 34 v.NPP, .op1 (.shl 51 51) v.NP2,
  .op1 (.add 25 24 51) v.r3, .op1 (.add 26 25 51) v.r4, .op1 (.add 27 26 51) v.r5,
  .op1 (.add 28 27 51) v.r6, .mul 50 15 15 v.M2, .mul 51 52 50 v.NM2, .op1 (.add 29 28 51) v.r7,
  .mul 51 52 11 v.NG, .op1 (.shl 51 51) v.NG2, .op1 (.add 22 29 51) v.HPL,
  .op1 (.copy 54 16) v.D, .op1 (.inc 54) v.D1, .mul 18 22 54 v.HP, .vm]
theorem msOf_len (v : SV) : (msOf v).length = 63 := rfl
theorem msOf_prog (v v' : SV) : (msOf v).map Mc.prog = (msOf v').map Mc.prog := rfl
section
variable {x : List Bool} {S : ℕ}
set_option maxRecDepth 20000 in
theorem ms_ok (v : SV) (B : ℕ) (st0 : St)
    (h0 : st0.w 0 = v.L) (h1 : st0.w 1 = v.n) (h2 : st0.w 2 = v.b) (hM : 2 ^ v.W = v.M)
    (eW : v.L * 16 = v.W) (elW : Nat.log 2 v.W = v.lW) (eln : Nat.log 2 v.n = v.ln)
    (ellK : Nat.log 2 v.ln = v.llK) (eK2h : v.llK / 2 = v.K2h) (eK : v.K2h / 2 = v.K)
    (eL1 : v.L1 = v.ln + 1) (eq2 : v.q2 = 2 * v.lq) (elW1 : v.lW1 = v.lW + 1)
    (eflg : (if v.q2 < v.lW1 then 1 else 0) = v.flg) (esb : (v.lW1 + (v.M - v.q2)) % v.M = v.sb)
    (efs : v.flg * v.sb = v.fs) (elx : (v.q2 + v.fs) % v.M = v.lx) (eg : 2 ^ v.c0 = v.g)
    (eQ : 2 ^ v.lq = v.Q) (eX : 2 ^ v.lx = v.X) (elN : Net.cs v.c0 v.K = v.lN)
    (eMW : 2 ^ v.lW1 = v.MW) (eK2 : v.K2 = 2 * v.K) (eF : 2 ^ v.K2 = v.F)
    (eD19 : v.F * 19 = v.D19) (eD : v.D = v.D19 + 1) (eLS1 : v.LS1 = v.lN + v.c0)
    (eLS2 : v.LS2 = v.LS1 + 5) (eLS : v.LS = v.LS2 + v.lx) (esz : 2 ^ v.LS = v.sz)
    (eN : 2 ^ v.lN = v.N) (eP : v.Q * v.Q = v.P) (enb : v.n * v.b = v.nb)
    (eNP : v.N * v.g = v.NP) (esz2 : v.sz2 = 2 * v.sz) (er1 : v.r1 = 2 * v.sz2)
    (eXMW : v.X * v.MW = v.XMW) (eNXM : v.NP * v.XMW = v.NXM) (er2 : v.r2 = v.r1 + v.NXM)
    (eNPP : v.NP * v.P = v.NPP) (eNP2 : v.NP2 = 2 * v.NPP) (er3 : v.r3 = v.r2 + v.NP2)
    (er4 : v.r4 = v.r3 + v.NP2) (er5 : v.r5 = v.r4 + v.NP2) (er6 : v.r6 = v.r5 + v.NP2)
    (eM2 : v.MW * v.MW = v.M2) (eNM2 : v.NP * v.M2 = v.NM2) (er7 : v.r7 = v.r6 + v.NM2)
    (eNG : v.NP * v.g = v.NG) (eNG2 : v.NG2 = 2 * v.NG) (eHPL : v.HPL = v.r7 + v.NG2)
    (eD1 : v.D1 = v.D + 1) (eHP : v.HPL * v.D1 = v.HP)
    (bHP : v.HP < v.M) (bHPL : v.HPL ≤ v.HP) (bD1 : v.D1 ≤ v.HP) (bXMW : v.XMW ≤ v.NXM)
    (bM2 : v.M2 ≤ v.NM2) (bP : v.P ≤ v.NPP) (bNP : v.NP ≤ v.NPP) (bg : v.g ≤ v.NP)
    (bN : v.N ≤ v.NP) (bQ : v.Q ≤ v.P) (bX : v.X ≤ v.XMW) (bMW : v.MW ≤ v.M2) (bK2 : v.K2 < v.F)
    (bLS : v.LS < v.sz) (bLSW : v.LS < v.W) (bc0 : v.c0 ≤ v.lN) (bc4 : 4 ≤ v.c0)
    (bq2 : v.q2 ≤ v.lx) (blW1W : v.lW1 < v.W) (bK2W : v.K2 < v.W) (bsb : v.sb < v.M)
    (bfs : v.fs ≤ v.sb) (bflg : v.flg ≤ 1) (bnb : v.nb < v.M) (bn : v.n < v.M) (bW : v.W < v.M)
    (blW : v.lW ≤ v.W) (bln : v.ln < v.W) (bllK : v.llK ≤ v.ln) (bW27 : 27 ≤ v.W)
    (bM : 100 ≤ v.M)
    (c0a : v.L1 ≤ Net.cs v.c0 v.K) (c0b : ∀ c', 4 ≤ c' → c' < v.c0 → Net.cs c' v.K < v.L1)
    (lqa : v.b + 1 ≤ 2 ^ v.lq * 2 ^ v.lq * v.W)
    (lqb : ∀ q', q' < v.lq → 2 ^ q' * 2 ^ q' * v.W < v.b + 1) (lqc : 4 * (v.b + 1) ≤ v.M)
    (k1 : opCost v.W S ≤ B) (k17 : (16 + 1) * opCost v.W S ≤ B)
    (k20 : (19 + 1) * opCost v.W S ≤ B) (k6 : (5 + 1) * opCost v.W S ≤ B)
    (k4 : (v.W + 2) * (4 * opCost v.W S) ≤ B) (k8 : (v.W + 2) * (8 * opCost v.W S) ≤ B)
    (kcs : (v.K + 2) * (8 * opCost v.W S) ≤ B)
    (kc0 : 5 * opCost v.W S + (v.K + 3) * (8 * opCost v.W S) +
      (v.c0 + 1) * ((v.K + 5) * (8 * opCost v.W S)) ≤ B)
    (klq : 5 * opCost v.W S + (v.lq + 1) * (5 * opCost v.W S) ≤ B)
    (kvm : 60 * opCost v.W S ≤ B) :
    runOk x v.W S B (msOf v) st0 := by
  simp (config := { decide := true }) only [msOf, runOk, Mc.ok, Mc.ev, Mc.dst, Mc.val, opDst,
    opOkB, Op.apply, set_w, h0, h1, h2, hM, if_true, if_false, true_and, and_true]
  and_intros
  all_goals first
    | omega
    | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
end
end RC
end CS494S
end


