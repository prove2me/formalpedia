-- Prove2me | Definitions.hex_4f.hex_12.Def_CountingLLL_DetCount_CL_Core
-- name    : CountingLLL_DetCount_CL_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:59:27.711179+00:00
-- url     : https://prove2.me/theorems/4f12d59f-e626-559a-9bc2-1b11d981c6e8
-- title:
--   Counting LLL II, Theorem 1.2 program verification: Core
-- statement:
--   Library unit `Core` of the machine-checked proof of Theorem 1.2 (deterministic approximate counting) of *A Counting and Sampling Lovász Local Lemma II*: a structured program language compiled to the bit-cost oracle RAM, the counting program (truncated 2-tree expansion estimator of Section 4, computed by a depth-first search over the decisions of Algorithm 1), its specifications, and fully proved correctness and cost lemmas. The unit consists of definitions and proved supporting lemmas only; it states no open problems.
-- source:
--   A Counting and Sampling Lovász Local Lemma II, Section 4 (Algorithm 1, Lemmas 4.1-4.3, Proof of Theorem 1.2)

import Definitions.hex_c6.hex_d7.Def_CountingLLL_DetCount_Machine
import Theorems.hex_3d.hex_d7.Thm_CountingLLL_DetCount_lemma_3_2
import Theorems.hex_fa.hex_c1.Thm_CountingLLL_DetCount_corollary_2_6
import Theorems.hex_13.hex_b9.Thm_CountingLLL_DetCount_tested_card_bound
import Theorems.hex_33.hex_e5.Thm_CountingLLL_DetCount_free1_card_sharp
section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount
def NL : ℕ := 48
def NA : ℕ := 16
def NR : ℕ := 4
inductive Stmt where
  | skip
  | lit (d : ℕ) (z : ℤ)
  | add (d a b : ℕ)
  | sub (d a b : ℕ)
  | mul (d a b : ℕ)
  | rload (d a : ℕ)
  | rstore (a b : ℕ)
  | aload (d j a : ℕ)
  | astore (j a b : ℕ)
  | query (d c base : ℕ)
  | seq (s t : Stmt)
  | ite (a b : ℕ) (s t : Stmt)
  | loop (a b : ℕ) (s : Stmt)
  | call (f : ℕ)
@[ext]
structure St where
  loc : ℕ → ℤ
  raw : ℤ → ℤ
  arr : ℕ → ℕ → ℤ
  depth : ℕ
  ops : ℕ
  oracle : ℕ
namespace St
def setLoc (s : St) (d : ℕ) (z : ℤ) : St := { s with loc := Function.update s.loc d z }
def tick (s : St) : St := { s with ops := s.ops + 1 }
def setRaw (s : St) (a z : ℤ) : St := { s with raw := Function.update s.raw a z }
def setArr (s : St) (j i : ℕ) (z : ℤ) : St :=
  { s with arr := Function.update s.arr j (Function.update (s.arr j) i z) }
end St
noncomputable def queryVal (Φ : CSP) (s : St) (c base : ℕ) : ℤ :=
  if h : 0 ≤ s.loc c ∧ (s.loc c).toNat < Φ.m then
    (if oracleAnswer Φ ⟨(s.loc c).toNat, h.2⟩ (fun j => s.raw (s.loc base + j)) then 1 else 0)
  else 0
def retSt (caller callee : St) : St where
  loc := fun i => if i < NR then callee.loc i else caller.loc i
  raw := callee.raw
  arr := callee.arr
  depth := caller.depth
  ops := callee.ops + 1
  oracle := callee.oracle
inductive Exec (Φ : CSP) (W : ℕ) (procs : List Stmt) : Stmt → St → St → Prop
  | skip (s : St) : Exec Φ W procs .skip s s
  | lit (d : ℕ) (z : ℤ) (s : St) (hd : d < NL) (hz : bl z ≤ W) :
      Exec Φ W procs (.lit d z) s ((s.setLoc d z).tick)
  | add (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
      (hz : bl (s.loc a + s.loc b) ≤ W) :
      Exec Φ W procs (.add d a b) s ((s.setLoc d (s.loc a + s.loc b)).tick)
  | sub (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
      (hz : bl (s.loc a - s.loc b) ≤ W) :
      Exec Φ W procs (.sub d a b) s ((s.setLoc d (s.loc a - s.loc b)).tick)
  | mul (d a b : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (hb : b < NL)
      (hz : bl (s.loc a * s.loc b) ≤ W) :
      Exec Φ W procs (.mul d a b) s ((s.setLoc d (s.loc a * s.loc b)).tick)
  | rload (d a : ℕ) (s : St) (hd : d < NL) (ha : a < NL) (h0 : 0 ≤ s.loc a) :
      Exec Φ W procs (.rload d a) s ((s.setLoc d (s.raw (s.loc a))).tick)
  | rstore (a b : ℕ) (s : St) (ha : a < NL) (hb : b < NL) (h0 : 0 ≤ s.loc a) :
      Exec Φ W procs (.rstore a b) s ((s.setRaw (s.loc a) (s.loc b)).tick)
  | aload (d j a : ℕ) (s : St) (hd : d < NL) (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL)
      (h0 : 0 ≤ s.loc a) :
      Exec Φ W procs (.aload d j a) s ((s.setLoc d (s.arr j (s.loc a).toNat)).tick)
  | astore (j a b : ℕ) (s : St) (hj1 : 1 ≤ j) (hj : j < NA) (ha : a < NL) (hb : b < NL)
      (h0 : 0 ≤ s.loc a) :
      Exec Φ W procs (.astore j a b) s ((s.setArr j (s.loc a).toNat (s.loc b)).tick)
  | query (d c base : ℕ) (s : St) (hd : d < NL) (hc : c < NL) (hb : base < NL)
      (h0 : 0 ≤ s.loc base) :
      Exec Φ W procs (.query d c base) s
        { (s.setLoc d (queryVal Φ s c base)).tick with oracle := s.oracle + 1 }
  | seq (S T : Stmt) (s₁ s₂ s₃ : St) :
      Exec Φ W procs S s₁ s₂ → Exec Φ W procs T s₂ s₃ → Exec Φ W procs (.seq S T) s₁ s₃
  | iteT (a b : ℕ) (S T : Stmt) (s s' : St) (ha : a < NL) (hb : b < NL)
      (h : s.loc a < s.loc b) :
      Exec Φ W procs S s s' → Exec Φ W procs (.ite a b S T) s s'.tick
  | iteF (a b : ℕ) (S T : Stmt) (s s' : St) (ha : a < NL) (hb : b < NL)
      (h : ¬ s.loc a < s.loc b) :
      Exec Φ W procs T s s' → Exec Φ W procs (.ite a b S T) s s'.tick
  | loopT (a b : ℕ) (S : Stmt) (s s₁ s₂ : St) (ha : a < NL) (hb : b < NL)
      (h : s.loc a < s.loc b) :
      Exec Φ W procs S s s₁ → Exec Φ W procs (.loop a b S) s₁ s₂ →
      Exec Φ W procs (.loop a b S) s s₂.tick
  | loopF (a b : ℕ) (S : Stmt) (s : St) (ha : a < NL) (hb : b < NL)
      (h : ¬ s.loc a < s.loc b) :
      Exec Φ W procs (.loop a b S) s s.tick
  | call (f : ℕ) (body : Stmt) (s s' : St) (hf : procs[f]? = some body)
      (hdep : s.depth + 1 < 2 ^ W) :
      Exec Φ W procs body { s with depth := s.depth + 1 } s' →
      Exec Φ W procs (.call f) s (retSt s s')
def initSt (raw0 : ℤ → ℤ) : St := ⟨fun _ => 0, raw0, fun _ _ => 0, 0, 0, 0⟩
def seqs : List Stmt → Stmt
  | [] => .skip
  | [S] => S
  | S :: T => .seq S (seqs T)
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
def R0 : ℕ := 0
def R1 : ℕ := 1
def VM : ℕ := 4
def VN : ℕ := 5
def VLEV : ℕ := 6
def VC0 : ℕ := 7
def VL : ℕ := 8
def VT : ℕ := 9
def VZ : ℕ := 10
def VO : ℕ := 11
def VLT : ℕ := 12
def VIDX : ℕ := 13
def VNW : ℕ := 14
def VNT : ℕ := 15
def VNF : ℕ := 16
def AQ : ℕ := 1
def ASOFF : ℕ := 2
def ASLEN : ℕ := 3
def ASV : ℕ := 4
def AADJ : ℕ := 5
def AFAM : ℕ := 6
def ATS : ℕ := 7
def ARS : ℕ := 8
def AMARK : ℕ := 9
def AWL : ℕ := 10
def APOS : ℕ := 11
def AVAL : ℕ := 12
def AF1 : ℕ := 13
def ATL : ℕ := 14
def PRHAT : ℕ := 0
def PENUM : ℕ := 1
def PASSIGN : ℕ := 2
open Stmt
def inc (i : ℕ) : Stmt := .add i i VO
def mov (d a : ℕ) : Stmt := .add d a VZ
def forUp (i n : ℕ) (body : Stmt) : Stmt := .seq (.lit i 0) (.loop i n (.seq body (inc i)))
def ifPos (a : ℕ) (S T : Stmt) : Stmt := .ite VZ a S T
def ifZero (a : ℕ) (S T : Stmt) : Stmt := .ite a VO S T
def ifNe (a b : ℕ) (S T : Stmt) : Stmt := .ite a b S (.ite b a S T)
def parseHL : Stmt := seqs [
  .lit VZ 0, .lit VO 1,
  .lit 17 1, .rload VN 17, .lit 17 2, .rload VM 17,
  forUp 18 VN (seqs [.lit 17 3, .add 17 17 18, .rload 19 17, .astore AQ 18 19]),
  .lit 20 3, .add 20 20 VN,
  .lit 21 0,
  forUp 18 VM (seqs [
     .rload 22 20, .astore ASLEN 18 22, .astore ASOFF 18 21, inc 20,
     forUp 23 22 (seqs [.add 17 20 23, .rload 19 17, .astore ASV 21 19, inc 21]),
     .add 20 20 22])]
def adjHL : Stmt :=
  forUp 18 VM (seqs [
     .add 24 18 VO,
     .aload 25 ASOFF 18, .aload 22 ASLEN 18,
     forUp 23 22 (seqs [.add 17 25 23, .aload 19 ASV 17, .astore AMARK 19 24]),
     forUp 26 VM (seqs [
        .lit 27 0,
        ifNe 18 26 (seqs [
           .aload 28 ASOFF 26, .aload 29 ASLEN 26,
           forUp 23 29 (seqs [.add 17 28 23, .aload 19 ASV 17, .aload 30 AMARK 19,
                             ifNe 30 24 .skip (.lit 27 1)])]) .skip,
        .mul 17 18 VM, .add 17 17 26, .astore AADJ 17 27])])
def budgetHL : Stmt := seqs [
  .lit 17 0, .rload 31 17,
  .add 32 VM VO, .add 32 32 VO,
  .lit 33 0, .lit 34 2,
  .loop 34 32 (seqs [.add 34 34 34, inc 33]),
  .add 17 31 33, .lit 19 6, .add 17 17 19, .lit 19 10, .mul VLT 17 19]
def productHL : Stmt := seqs [
  .lit 35 1, .lit 36 1,
  forUp 18 VN (seqs [.aload 19 AQ 18, .mul 35 35 19]),
  forUp 37 VM (seqs [
     forUp 18 VM (.ite 37 18 (.astore AFAM 18 VZ) (.astore AFAM 18 VO)),
     .lit VLEV 0, mov VC0 37, mov VL VLT,
     .call PRHAT,
     .sub 17 R1 R0, .mul 35 35 17, .mul 36 36 R1])]
def mainHL : Stmt := seqs [parseHL, adjHL, budgetHL, productHL]
def OUTA : ℕ := 35
def OUTB : ℕ := 36
def rhatHL : Stmt :=
  .ite VL VO (seqs [.lit R0 0, .lit R1 1])
   (seqs [
     .mul 17 VLEV VM,
     forUp 18 VM (seqs [.add 19 17 18, .astore ATS 19 VZ, .astore ARS 19 VZ]),
     .add 19 17 VC0, .astore ATS 19 VO,
     .lit VT 1, .lit R0 0, .lit R1 1,
     .call PENUM])
def testHL : Stmt := seqs [
  .add 23 17 19, .aload 24 AFAM 23, .aload 25 ATS 23, .aload 26 ARS 23,
  .lit 20 0,
  ifPos 24 (ifZero 25 (ifZero 26 (seqs [
      .lit 27 0, .lit 28 0,
      forUp 29 VM (seqs [
         .add 23 17 29, .aload 30 ATS 23,
         ifPos 30 (seqs [
            .mul 31 19 VM, .add 31 31 29, .aload 32 AADJ 31, ifPos 32 (.lit 27 1) .skip,
            forUp 33 VM (seqs [
               .add 23 17 33, .aload 34 AFAM 23,
               ifPos 34 (seqs [.mul 31 19 VM, .add 31 31 33, .aload 32 AADJ 31,
                               .mul 35 33 VM, .add 35 35 29, .aload 36 AADJ 35,
                               .mul 32 32 36, ifPos 32 (.lit 28 1) .skip]) .skip])]) .skip]),
      ifPos 27 .skip (ifPos 28 (.lit 20 1) .skip)]) .skip) .skip) .skip]
def searchHL : Stmt := seqs [
  .lit 18 0, .lit 19 0,
  .loop 19 VM (seqs [
      testHL,
      ifPos 20 (seqs [.lit 18 1, mov 21 19, mov 19 VM]) (inc 19)])]
def addVarsHL (c : ℕ) : Stmt := seqs [
  .aload 25 ASOFF c, .aload 26 ASLEN c,
  forUp 27 26 (seqs [.add 28 25 27, .aload 29 ASV 28, .aload 30 AMARK 29,
       ifZero 30 (seqs [.astore AMARK 29 VO, .astore APOS 29 VNW, .astore AWL VNW 29, inc VNW])
         .skip])]
def listsHL : Stmt := seqs [
  .lit VNT 0, .lit VNF 0,
  forUp 22 VM (seqs [
     .add 23 17 22, .aload 24 ATS 23,
     ifPos 24 (seqs [.astore ATL VNT 22, inc VNT])
       (seqs [.aload 25 AFAM 23, .aload 26 ARS 23,
              ifPos 25 (ifZero 26 (seqs [
                  .lit 27 0,
                  forUp 29 VM (seqs [.add 23 17 29, .aload 30 ATS 23,
                      ifPos 30 (seqs [.mul 31 22 VM, .add 31 31 29, .aload 32 AADJ 31,
                                      ifPos 32 (.lit 27 1) .skip]) .skip]),
                  ifPos 27 (seqs [.astore AF1 VNF 22, inc VNF]) .skip]) .skip) .skip])])]
def varsHL : Stmt := seqs [
  forUp 22 VN (.astore AMARK 22 VZ),
  .lit VNW 0,
  forUp 22 VNT (seqs [.aload 24 ATL 22, addVarsHL 24]),
  forUp 22 VNF (seqs [.aload 24 AF1 22, addVarsHL 24])]
def countHL : Stmt := seqs [
  mov 38 R0, mov 39 R1,
  .lit R0 0, .lit R1 0, .lit VIDX 0,
  .call PASSIGN,
  mov 40 R0, mov 41 R1]
def signHL : Stmt := seqs [
  .lit 42 1, .sub 43 VT VO,
  forUp 22 43 (.sub 42 VZ 42),
  .mul 40 40 42]
def childFamHL : Stmt := seqs [
  .add 44 VLEV VO, .mul 45 44 VM,
  forUp 22 VM (seqs [
     .add 23 17 22, .aload 25 AFAM 23, .aload 24 ATS 23, .aload 26 ARS 23, .add 27 24 26,
     .lit 28 0, ifPos 25 (ifZero 27 (.lit 28 1) .skip) .skip,
     .add 23 45 22, .astore AFAM 23 28])]
def childLoopHL : Stmt := seqs [
  .sub 46 VL VT,
  forUp 22 VM (seqs [
     .add 23 17 22, .aload 24 ATS 23, .aload 26 ARS 23, .add 27 24 26,
     ifPos 27 (ifNe 22 37 (seqs [
        .add 23 45 22, .astore AFAM 23 VO,
        mov VLEV 44, mov VC0 22, mov VL 46,
        .call PRHAT,
        .mul 40 40 R1, .sub 47 R1 R0, .mul 41 41 47]) .skip) .skip])]
def accumHL : Stmt := seqs [.mul 30 38 41, .mul 31 40 39, .add R0 30 31, .mul R1 39 41]
def leafHL : Stmt := seqs [mov 37 VC0, listsHL, varsHL, countHL, signHL, childFamHL,
  childLoopHL, accumHL]
def enumHL : Stmt := seqs [
  .mul 17 VLEV VM,
  searchHL,
  ifPos 18
    (seqs [
       .ite VT VL (seqs [.add 22 17 21, .astore ATS 22 VO, inc VT, .call PENUM,
                         .add 22 17 21, .astore ATS 22 VZ, .sub VT VT VO]) .skip,
       .add 22 17 21, .astore ARS 22 VO, .call PENUM, .add 22 17 21, .astore ARS 22 VZ])
    leafHL]
def writeQHL (c : ℕ) : Stmt := seqs [
  .aload 25 ASOFF c, .aload 26 ASLEN c,
  forUp 27 26 (seqs [.add 28 25 27, .aload 29 ASV 28, .aload 30 APOS 29, .aload 31 AVAL 30,
                     .rstore 27 31])]
def evalHL : Stmt := seqs [
  .lit 20 1,
  forUp 21 VNF (seqs [.aload 22 AF1 21, writeQHL 22, .query 23 22 VZ,
                      ifZero 23 (.lit 20 0) .skip]),
  ifPos 20 (seqs [
     inc R1,
     .lit 24 1,
     forUp 21 VNT (seqs [.aload 22 ATL 21, writeQHL 22, .query 23 22 VZ,
                         ifPos 23 (.lit 24 0) .skip]),
     ifPos 24 (inc R0) .skip]) .skip]
def assignHL : Stmt :=
  .ite VIDX VNW
    (seqs [.aload 17 AWL VIDX, .aload 18 AQ 17,
           forUp 19 18 (seqs [.astore AVAL VIDX 19, inc VIDX, .call PASSIGN, .sub VIDX VIDX VO])])
    evalHL
def procsHL : List Stmt := [rhatHL, enumHL, assignHL]
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
variable (Φ : CSP)
def DP : ℕ := Φ.m + Φ.n + 4
noncomputable def leafVars (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) :
    Finset (Fin Φ.n) :=
  (T ∪ Φ.free1 E c₀ T).biUnion Φ.scope
noncomputable def leafAsg (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (T : Finset (Fin Φ.m)) : ℕ :=
  ∏ v ∈ leafVars Φ E c₀ T, Φ.q v
noncomputable def costR : ℕ → Finset (Fin Φ.m) → Fin Φ.m → ℕ
  | 0, _, _ => 256 * (Φ.m + 1)
  | L + 1, E, c₀ => 256 * (Φ.m + 1) +
    ∑ T ∈ (Φ.twoTrees E c₀).filter (fun T => T.card ≤ L + 1),
      (256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * leafAsg Φ E c₀ T +
       ∑ j : Fin (Φ.ell E c₀ T),
        (if 0 < T.card then
          costR (L + 1 - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j)
            (Φ.enumRest E c₀ T j) + 256 * (Φ.m + 1)
         else 0))
termination_by L _ _ => L
decreasing_by all_goals omega
noncomputable def leafCost (Lb : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m)
    (T : Finset (Fin Φ.m)) : ℕ :=
  256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * leafAsg Φ E c₀ T +
  ∑ j : Fin (Φ.ell E c₀ T),
    (costR Φ (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j)
      (Φ.enumRest E c₀ T j) + 256 * (Φ.m + 1))
noncomputable def leafTerm (Lb : ℕ) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m)
    (T : Finset (Fin Φ.m)) : ℝ :=
  (-1 : ℝ) ^ (T.card - 1) * Φ.treeCoeff E c₀ T *
    ∏ j : Fin (Φ.ell E c₀ T),
      1 / (1 - Φ.rhat (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j)
        (Φ.enumRest E c₀ T j))
noncomputable def costMax (Lt : ℕ) : ℕ :=
  (Finset.range (Lt + 1)).sup fun L =>
    (Finset.univ : Finset (Finset (Fin Φ.m))).sup fun E =>
      (Finset.univ : Finset (Fin Φ.m)).sup fun c => costR Φ L E c
def idxB (Lt : ℕ) : ℕ := (Lt + 4) * (Φ.m + Φ.n + 4) ^ 4
noncomputable def capBits (Lt : ℕ) : ℕ :=
  (Φ.m + Φ.n + 1) * (costMax Φ Lt + Φ.qmax + 2) + Nat.size (idxB Φ Lt)
noncomputable def mainOps (Lt : ℕ) : ℕ :=
  256 * (Φ.m + Φ.n + 2) ^ 3 * (Φ.kmax + 1) + 64 * (Lt + 4) +
    Φ.m * (costMax Φ Lt + 256 * (Φ.m + 1))
def topBudget (s : ℕ) : ℕ := 10 * (s + Nat.log2 (Φ.m + 1) + 6)
noncomputable def Zhat (L : ℕ) : ℝ :=
  (∏ v, (Φ.q v : ℝ)) *
    ∏ i : Fin Φ.m, (1 - Φ.rhat L (Finset.univ.filter (fun j : Fin Φ.m => j.val < i.val + 1)) i)
noncomputable def candSet (E T R : Finset (Fin Φ.m)) : Finset (Fin Φ.m) := by
  classical
  exact E.filter (fun c => c ∉ R ∧ distSet (Φ.depGraph E) c T = 2)
inductive Reach (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (Lb : ℕ) :
    Finset (Fin Φ.m) → Finset (Fin Φ.m) → Prop
  | init : Reach E c₀ Lb {c₀} ∅
  | acc (T R : Finset (Fin Φ.m)) (h : (candSet Φ E T R).Nonempty) :
      Reach E c₀ Lb T R → T.card < Lb → Reach E c₀ Lb (insert ((candSet Φ E T R).min' h) T) R
  | rej (T R : Finset (Fin Φ.m)) (h : (candSet Φ E T R).Nonempty) :
      Reach E c₀ Lb T R → Reach E c₀ Lb T (insert ((candSet Φ E T R).min' h) R)
noncomputable def Below (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (Lb : ℕ)
    (T R : Finset (Fin Φ.m)) : Finset (Finset (Fin Φ.m)) := by
  classical
  exact (Φ.twoTrees E c₀).filter (fun T' => T'.card ≤ Lb ∧ T ⊆ T' ∧ Disjoint T' R)
def SetAt (s : St) (j lev : ℕ) (S : Finset (Fin Φ.m)) : Prop :=
  ∀ c : Fin Φ.m, s.arr j (lev * Φ.m + c.val) = if c ∈ S then 1 else 0
def ListAt (s : St) (j : ℕ) (l : List ℤ) : Prop :=
  ∀ i (h : i < l.length), s.arr j i = l[i]
structure LayS (s : St) : Prop where
  m : s.loc VM = Φ.m
  n : s.loc VN = Φ.n
  z : s.loc VZ = 0
  o : s.loc VO = 1
  q : ∀ v : Fin Φ.n, s.arr AQ v.val = Φ.q v
  slen : ∀ c : Fin Φ.m, s.arr ASLEN c.val = (Φ.scope c).card
  soff : ∀ c : Fin Φ.m, 0 ≤ s.arr ASOFF c.val
  soff_le : ∀ c : Fin Φ.m, s.arr ASOFF c.val ≤ Φ.m * Φ.n
  sv : ∀ (c : Fin Φ.m) (j : ℕ) (hj : j < (scopeList Φ c).length),
    s.arr ASV ((s.arr ASOFF c.val).toNat + j) = (((scopeList Φ c)[j]'hj).val : ℤ)
open Classical in
structure Lay (s : St) : Prop extends LayS Φ s where
  adj : ∀ c c' : Fin Φ.m,
    s.arr AADJ (c.val * Φ.m + c'.val) = if c ≠ c' ∧ Φ.Overlap c c' then 1 else 0
noncomputable def sortedZ (S : Finset (Fin Φ.m)) : List ℤ :=
  (S.sort (· ≤ ·)).map (fun c => (c.val : ℤ))
def RhatSpec (W Lt L : ℕ) : Prop :=
  ∀ (s : St) (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev : ℕ),
    Lay Φ s → SetAt Φ s AFAM lev E → c₀ ∈ E →
    s.loc VLEV = lev → s.loc VC0 = c₀.val → s.loc VL = L →
    lev + L ≤ Lt → capBits Φ Lt ≤ W → s.depth + (L + 3) * DP Φ < 2 ^ W →
    ∃ s', Exec Φ W procsHL (.call PRHAT) s s' ∧
      0 < s'.loc R1 ∧ ((s'.loc R0 : ℝ) / (s'.loc R1 : ℝ) = Φ.rhat L E c₀) ∧
      |s'.loc R0| ≤ 2 ^ costR Φ L E c₀ ∧ s'.loc R1 ≤ 2 ^ costR Φ L E c₀ ∧
      Lay Φ s' ∧ (∀ i < (lev + 1) * Φ.m, s'.arr AFAM i = s.arr AFAM i) ∧
      (∀ i < lev * Φ.m, s'.arr ATS i = s.arr ATS i ∧ s'.arr ARS i = s.arr ARS i) ∧
      (∀ i, NR ≤ i → s'.loc i = s.loc i) ∧ s'.depth = s.depth ∧
      s'.ops ≤ s.ops + costR Φ L E c₀ ∧ s'.oracle ≤ s.oracle + costR Φ L E c₀
def EnumPre (W Lt Lb : ℕ) (E T R : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St) :
    Prop :=
  Lay Φ s ∧ SetAt Φ s AFAM lev E ∧ SetAt Φ s ATS lev T ∧ SetAt Φ s ARS lev R ∧
  Reach Φ E c₀ Lb T R ∧ c₀ ∈ E ∧ 1 ≤ Lb ∧
  s.loc VLEV = lev ∧ s.loc VC0 = c₀.val ∧ s.loc VL = Lb ∧ s.loc VT = T.card ∧
  0 < s.loc R1 ∧ |s.loc R0| ≤ 2 ^ h ∧ s.loc R1 ≤ 2 ^ h ∧
  lev + Lb ≤ Lt ∧ capBits Φ Lt ≤ W ∧
  h + (∑ T' ∈ Below Φ E c₀ Lb T R, leafCost Φ Lb E c₀ T') + 2 ≤ W ∧
  s.depth + (Φ.m - T.card - R.card) + 1 + (Lb + 2) * DP Φ < 2 ^ W
def EnumSpec (W Lt Lb : ℕ) : Prop :=
  ∀ (E T R : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St),
    EnumPre Φ W Lt Lb E T R c₀ lev h s →
    ∃ s', Exec Φ W procsHL (.call PENUM) s s' ∧
      0 < s'.loc R1 ∧
      ((s'.loc R0 : ℝ) / (s'.loc R1 : ℝ) = (s.loc R0 : ℝ) / (s.loc R1 : ℝ) +
        ∑ T' ∈ Below Φ E c₀ Lb T R, leafTerm Φ Lb E c₀ T') ∧
      |s'.loc R0| ≤ 2 ^ (h + ∑ T' ∈ Below Φ E c₀ Lb T R, leafCost Φ Lb E c₀ T') ∧
      s'.loc R1 ≤ 2 ^ (h + ∑ T' ∈ Below Φ E c₀ Lb T R, leafCost Φ Lb E c₀ T') ∧
      Lay Φ s' ∧
      (∀ i < (lev + 1) * Φ.m,
        s'.arr AFAM i = s.arr AFAM i ∧ s'.arr ATS i = s.arr ATS i ∧ s'.arr ARS i = s.arr ARS i) ∧
      (∀ i, NR ≤ i → s'.loc i = s.loc i) ∧ s'.depth = s.depth ∧
      s'.ops ≤ s.ops + ∑ T' ∈ Below Φ E c₀ Lb T R, leafCost Φ Lb E c₀ T' ∧
      s'.oracle ≤ s.oracle + ∑ T' ∈ Below Φ E c₀ Lb T R, leafCost Φ Lb E c₀ T'
def LeafPre (W Lt Lb : ℕ) (E T : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St) : Prop :=
  Lay Φ s ∧ SetAt Φ s AFAM lev E ∧ SetAt Φ s ATS lev T ∧
  SetAt Φ s ARS lev (Φ.rejected E c₀ T) ∧
  T ∈ Φ.twoTrees E c₀ ∧ T.card ≤ Lb ∧ c₀ ∈ E ∧ 1 ≤ Lb ∧
  s.loc VLEV = lev ∧ s.loc VC0 = c₀.val ∧ s.loc VL = Lb ∧ s.loc VT = T.card ∧
  s.loc 17 = lev * Φ.m ∧
  0 < s.loc R1 ∧ |s.loc R0| ≤ 2 ^ h ∧ s.loc R1 ≤ 2 ^ h ∧
  lev + Lb ≤ Lt ∧ capBits Φ Lt ≤ W ∧
  h + leafCost Φ Lb E c₀ T + 2 ≤ W ∧
  s.depth + (Lb + 2) * DP Φ < 2 ^ W
def LeafSpec (W Lt Lb : ℕ) : Prop :=
  ∀ (E T : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St),
    LeafPre Φ W Lt Lb E T c₀ lev h s →
    ∃ s', Exec Φ W procsHL leafHL s s' ∧
      0 < s'.loc R1 ∧
      ((s'.loc R0 : ℝ) / (s'.loc R1 : ℝ) = (s.loc R0 : ℝ) / (s.loc R1 : ℝ) +
        leafTerm Φ Lb E c₀ T) ∧
      |s'.loc R0| ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) ∧
      s'.loc R1 ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) ∧
      Lay Φ s' ∧
      (∀ i < (lev + 1) * Φ.m,
        s'.arr AFAM i = s.arr AFAM i ∧ s'.arr ATS i = s.arr ATS i ∧ s'.arr ARS i = s.arr ARS i) ∧
      s'.depth = s.depth ∧
      s'.ops + 128 * (Φ.m + Φ.n + 2) ^ 4 ≤ s.ops + leafCost Φ Lb E c₀ T ∧
      s'.oracle ≤ s.oracle + leafCost Φ Lb E c₀ T
noncomputable def progFree1 (E T R : Finset (Fin Φ.m)) : Finset (Fin Φ.m) := by
  classical
  exact E.filter (fun c => c ∉ T ∧ c ∉ R ∧ ∃ t ∈ T, c ≠ t ∧ Φ.Overlap c t)
def ListsSpec (W Lt : ℕ) : Prop :=
  ∀ (E T R : Finset (Fin Φ.m)) (lev : ℕ) (s : St),
    Lay Φ s → SetAt Φ s AFAM lev E → SetAt Φ s ATS lev T → SetAt Φ s ARS lev R →
    T ⊆ E → s.loc 17 = lev * Φ.m → lev ≤ Lt → capBits Φ Lt ≤ W →
    ∃ s', Exec Φ W procsHL listsHL s s' ∧
      s'.loc VNT = T.card ∧ ListAt s' ATL (sortedZ Φ T) ∧
      s'.loc VNF = (progFree1 Φ E T R).card ∧ ListAt s' AF1 (sortedZ Φ (progFree1 Φ E T R)) ∧
      (∀ j, j ≠ ATL → j ≠ AF1 → s'.arr j = s.arr j) ∧
      (∀ i, i ≠ VNT → i ≠ VNF → (i < 22 ∨ 33 ≤ i) → s'.loc i = s.loc i) ∧
      s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s.ops + 40 * (Φ.m + Φ.n + 2) ^ 2
def VarsSpec (W Lt : ℕ) : Prop :=
  ∀ (T F : Finset (Fin Φ.m)) (s : St),
    Lay Φ s → ListAt s ATL (sortedZ Φ T) → s.loc VNT = T.card →
    ListAt s AF1 (sortedZ Φ F) → s.loc VNF = F.card → capBits Φ Lt ≤ W →
    ∃ s', Exec Φ W procsHL varsHL s s' ∧
      ∃ wl : List (Fin Φ.n), wl.Nodup ∧ wl.toFinset = (T ∪ F).biUnion Φ.scope ∧
        s'.loc VNW = wl.length ∧ ListAt s' AWL (wl.map (fun v => (v.val : ℤ))) ∧
        (∀ j (hj : j < wl.length), s'.arr APOS (wl[j]'hj).val = j) ∧
      (∀ j, j ≠ AMARK → j ≠ APOS → j ≠ AWL → s'.arr j = s.arr j) ∧
      (∀ i, i ≠ VNW → (i < 22 ∨ 31 ≤ i) → s'.loc i = s.loc i) ∧
      s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      s'.ops ≤ s.ops + 40 * (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1)
def CountSpec (W Lt : ℕ) : Prop :=
  ∀ (T F : Finset (Fin Φ.m)) (wl : List (Fin Φ.n)) (s : St),
    Lay Φ s → ListAt s ATL (sortedZ Φ T) → s.loc VNT = T.card →
    ListAt s AF1 (sortedZ Φ F) → s.loc VNF = F.card →
    wl.Nodup → wl.toFinset = (T ∪ F).biUnion Φ.scope →
    s.loc VNW = wl.length → ListAt s AWL (wl.map (fun v => (v.val : ℤ))) →
    (∀ j (hj : j < wl.length), s.arr APOS (wl[j]'hj).val = j) →
    capBits Φ Lt ≤ W → (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) + 2 ≤ W →
    s.depth + Φ.n + 3 < 2 ^ W →
    |s.loc R0| < 2 ^ W → |s.loc R1| < 2 ^ W → Disjoint T F →
    ∃ s', Exec Φ W procsHL countHL s s' ∧
      s'.loc 38 = s.loc R0 ∧ s'.loc 39 = s.loc R1 ∧
      0 ≤ s'.loc 40 ∧ s'.loc 40 ≤ s'.loc 41 ∧
      s'.loc 41 ≤ ((∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v : ℕ) : ℤ) ∧
      (0 < Φ.Z F → 0 < s'.loc 41 ∧
        (s'.loc 40 : ℝ) / (s'.loc 41 : ℝ) = Φ.condProb (Φ.ViolAll T) (Φ.SatAll F)) ∧
      (∀ j, j ≠ AVAL → s'.arr j = s.arr j) ∧
      (∀ i, i ∉ [R0, R1, 2, 3, VIDX, 38, 39, 40, 41] → s'.loc i = s.loc i) ∧
      s'.depth = s.depth ∧
      s'.ops ≤ s.ops + 64 * (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) * (Φ.m + Φ.n + 2) * (Φ.kmax + 1) ∧
      s'.oracle ≤ s.oracle + (∏ v ∈ (T ∪ F).biUnion Φ.scope, Φ.q v) * (Φ.m + 1)
def LeafBSpec (W Lt Lb : ℕ) : Prop :=
  ∀ (E T : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (lev h : ℕ) (s : St),
    Lay Φ s → SetAt Φ s AFAM lev E → SetAt Φ s ATS lev T →
    SetAt Φ s ARS lev (Φ.rejected E c₀ T) →
    T ∈ Φ.twoTrees E c₀ → T.card ≤ Lb → c₀ ∈ E → 1 ≤ Lb →
    s.loc VLEV = lev → s.loc VC0 = c₀.val → s.loc VL = Lb → s.loc VT = T.card →
    s.loc 17 = lev * Φ.m → s.loc 37 = c₀.val →
    0 < s.loc 39 → |s.loc 38| ≤ 2 ^ h → s.loc 39 ≤ 2 ^ h →
    0 ≤ s.loc 40 → s.loc 40 ≤ s.loc 41 → 0 < s.loc 41 →
    s.loc 41 ≤ (leafAsg Φ E c₀ T : ℤ) →
    (s.loc 40 : ℝ) / (s.loc 41 : ℝ) = Φ.treeCoeff E c₀ T →
    lev + Lb ≤ Lt → capBits Φ Lt ≤ W → h + leafCost Φ Lb E c₀ T + 2 ≤ W →
    s.depth + (Lb + 2) * DP Φ < 2 ^ W →
    (∀ L' < Lb, RhatSpec Φ W Lt L') →
    ∃ s', Exec Φ W procsHL (seqs [signHL, childFamHL, childLoopHL, accumHL]) s s' ∧
      0 < s'.loc R1 ∧
      ((s'.loc R0 : ℝ) / (s'.loc R1 : ℝ) = (s.loc 38 : ℝ) / (s.loc 39 : ℝ) +
        leafTerm Φ Lb E c₀ T) ∧
      |s'.loc R0| ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) ∧
      s'.loc R1 ≤ 2 ^ (h + leafCost Φ Lb E c₀ T) ∧
      Lay Φ s' ∧
      (∀ i < (lev + 1) * Φ.m,
        s'.arr AFAM i = s.arr AFAM i ∧ s'.arr ATS i = s.arr ATS i ∧ s'.arr ARS i = s.arr ARS i) ∧
      s'.depth = s.depth ∧
      s'.ops ≤ s.ops + 64 * (Φ.m + Φ.n + 2) ^ 2 +
        ∑ j : Fin (Φ.ell E c₀ T),
          (costR Φ (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j)
            (Φ.enumRest E c₀ T j) + 64 * (Φ.m + 1)) ∧
      s'.oracle ≤ s.oracle +
        ∑ j : Fin (Φ.ell E c₀ T),
          costR Φ (Lb - T.card) (Φ.prefixFam (Φ.free E c₀ T) (Φ.enumRest E c₀ T) j)
            (Φ.enumRest E c₀ T j)
def ParseSpec (W s₀ : ℕ) : Prop :=
  Nat.size (idxB Φ s₀) ≤ W →
    ∃ s', Exec Φ W procsHL parseHL (initSt (countingInput Φ s₀)) s' ∧
      LayS Φ s' ∧ (∀ i, s'.arr AMARK i = 0) ∧ s'.raw = countingInput Φ s₀ ∧ s'.depth = 0 ∧
      s'.oracle = 0 ∧
      s'.ops ≤ 32 * (Φ.m + Φ.n + 2) ^ 2 * (Φ.kmax + 1)
def AdjSpec (W : ℕ) : Prop :=
  ∀ s : St, LayS Φ s → (∀ i, s.arr AMARK i ≤ 0) → Nat.size (idxB Φ 0) ≤ W →
    ∃ s', Exec Φ W procsHL adjHL s s' ∧ Lay Φ s' ∧
      s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      (∀ i, (i < 17 ∨ 31 ≤ i) → s'.loc i = s.loc i) ∧
      s'.ops ≤ s.ops + 64 * (Φ.m + Φ.n + 2) ^ 3 * (Φ.kmax + 1)
def BudgetSpec (W s₀ : ℕ) : Prop :=
  ∀ s : St, s.loc VM = Φ.m → s.loc VO = 1 → s.raw 0 = s₀ →
    Nat.size (idxB Φ (topBudget Φ s₀)) ≤ W →
    ∃ s', Exec Φ W procsHL budgetHL s s' ∧ s'.loc VLT = topBudget Φ s₀ ∧
      s'.arr = s.arr ∧ s'.raw = s.raw ∧ s'.depth = s.depth ∧ s'.oracle = s.oracle ∧
      (∀ i, i ∉ [17, 19, 31, 32, 33, 34, VLT] → s'.loc i = s.loc i) ∧
      s'.ops ≤ s.ops + 16 * (Φ.m + 4)
def ProductSpec (W Lt : ℕ) : Prop :=
  ∀ s : St, Lay Φ s → s.loc VLT = Lt → capBits Φ Lt ≤ W → s.depth = 0 →
    RhatSpec Φ W Lt Lt →
    ∃ s', Exec Φ W procsHL productHL s s' ∧
      0 < s'.loc OUTB ∧ (s'.loc OUTA : ℝ) / (s'.loc OUTB : ℝ) = Zhat Φ Lt ∧
      s'.ops ≤ s.ops + 8 * (Φ.n + 2) + Φ.m * (costMax Φ Lt + 256 * (Φ.m + 1)) ∧
      s'.oracle ≤ s.oracle + Φ.m * costMax Φ Lt
end CountingLLL.DetCount.HL
namespace CountingLLL.DetCount.HL
def CompilerOK : Prop :=
  ∀ (main : Stmt) (procs : List Stmt) (a b : ℕ), a < NL → b < NL →
    ∃ (P : Program) (K : ℕ), ∀ (Φ : CSP) (W : ℕ) (raw0 : ℤ → ℤ) (s' : St),
      (∀ c, (Φ.scope c).card ≤ W) → (∀ z, 0 ≤ z → bl (raw0 z) ≤ W) →
      Exec Φ W procs main (initSt raw0) s' →
      ∃ t : ℕ,
        (run Φ P (initState (fun z => if 0 ≤ z then raw0 z else 0) (fun _ => 0)) t).out =
          some (s'.loc a, s'.loc b) ∧
        (run Φ P (initState (fun z => if 0 ≤ z then raw0 z else 0) (fun _ => 0)) t).oracle =
          s'.oracle ∧
        (run Φ P (initState (fun z => if 0 ≤ z then raw0 z else 0) (fun _ => 0)) t).time ≤
          K * (s'.ops + 1) * (W + 1) ^ 2
def CostBound : Prop :=
  ∀ (Φ : CSP) (L : ℕ) (E : Finset (Fin Φ.m)) (c : Fin Φ.m),
    costR Φ L E c ≤
      256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * Φ.qmax ^ Φ.kmax *
        (64 * (Φ.Dmax + 1) ^ 4 * (Φ.qmax ^ Φ.kmax) ^ (Φ.Dmax + 1)) ^ L
def ArithOK : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ Φ : CSP, Φ.Standing → Φ.Condition11 → ∀ ε : ℝ, 0 < ε → ε < 1 →
      (((K * (mainOps Φ (topBudget Φ (precisionCode ε)) + 1) *
          (capBits Φ (topBudget Φ (precisionCode ε)) + 1) ^ 2 : ℕ) : ℝ) ≤
        ((Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε) ^ (C * Φ.kmax * Φ.Dmax * Real.log Φ.qmax)) ∧
      ((mainOps Φ (topBudget Φ (precisionCode ε)) : ℕ) : ℝ) ≤
        ((Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε) ^ (C * Φ.kmax * Φ.Dmax * Real.log Φ.qmax)
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section simp
variable (s : St) (d j i : ℕ) (z a : ℤ)
@[simp] theorem setLoc_loc : (s.setLoc d z).loc = Function.update s.loc d z := rfl
@[simp] theorem setLoc_raw : (s.setLoc d z).raw = s.raw := rfl
@[simp] theorem setLoc_arr : (s.setLoc d z).arr = s.arr := rfl
@[simp] theorem setLoc_depth : (s.setLoc d z).depth = s.depth := rfl
@[simp] theorem setLoc_ops : (s.setLoc d z).ops = s.ops := rfl
@[simp] theorem setLoc_oracle : (s.setLoc d z).oracle = s.oracle := rfl
@[simp] theorem tick_loc : s.tick.loc = s.loc := rfl
@[simp] theorem tick_raw : s.tick.raw = s.raw := rfl
@[simp] theorem tick_arr : s.tick.arr = s.arr := rfl
@[simp] theorem tick_depth : s.tick.depth = s.depth := rfl
@[simp] theorem tick_ops : s.tick.ops = s.ops + 1 := rfl
@[simp] theorem tick_oracle : s.tick.oracle = s.oracle := rfl
@[simp] theorem setRaw_loc : (s.setRaw a z).loc = s.loc := rfl
@[simp] theorem setRaw_raw : (s.setRaw a z).raw = Function.update s.raw a z := rfl
@[simp] theorem setRaw_arr : (s.setRaw a z).arr = s.arr := rfl
@[simp] theorem setRaw_depth : (s.setRaw a z).depth = s.depth := rfl
@[simp] theorem setRaw_ops : (s.setRaw a z).ops = s.ops := rfl
@[simp] theorem setRaw_oracle : (s.setRaw a z).oracle = s.oracle := rfl
@[simp] theorem setArr_loc : (s.setArr j i z).loc = s.loc := rfl
@[simp] theorem setArr_raw : (s.setArr j i z).raw = s.raw := rfl
@[simp] theorem setArr_arr :
    (s.setArr j i z).arr = Function.update s.arr j (Function.update (s.arr j) i z) := rfl
@[simp] theorem setArr_depth : (s.setArr j i z).depth = s.depth := rfl
@[simp] theorem setArr_ops : (s.setArr j i z).ops = s.ops := rfl
@[simp] theorem setArr_oracle : (s.setArr j i z).oracle = s.oracle := rfl
theorem retSt_loc (s s' : St) (i : ℕ) :
    (retSt s s').loc i = if i < NR then s'.loc i else s.loc i := rfl
@[simp] theorem retSt_raw (s s' : St) : (retSt s s').raw = s'.raw := rfl
@[simp] theorem retSt_arr (s s' : St) : (retSt s s').arr = s'.arr := rfl
@[simp] theorem retSt_depth (s s' : St) : (retSt s s').depth = s.depth := rfl
@[simp] theorem retSt_ops (s s' : St) : (retSt s s').ops = s'.ops + 1 := rfl
@[simp] theorem retSt_oracle (s s' : St) : (retSt s s').oracle = s'.oracle := rfl
end simp
section rules
variable {Φ : CSP} {W : ℕ} {procs : List Stmt}
theorem seqs_cons_cons (S T : Stmt) (rest : List Stmt) :
    seqs (S :: T :: rest) = .seq S (seqs (T :: rest)) := rfl
theorem seqs_single (S : Stmt) : seqs [S] = S := rfl
theorem Exec.depth_eq {S : Stmt} {s s' : St} (h : Exec Φ W procs S s s') : s'.depth = s.depth := by
  induction h <;> simp_all [St.setLoc, St.tick, St.setRaw, St.setArr, retSt]
theorem Exec.ops_le {S : Stmt} {s s' : St} (h : Exec Φ W procs S s s') : s.ops ≤ s'.ops := by
  induction h with
  | skip => exact le_rfl
  | _ => (try simp only [St.setLoc, St.tick, St.setRaw, St.setArr, retSt] at *) <;> omega
theorem Exec.oracle_le {S : Stmt} {s s' : St} (h : Exec Φ W procs S s s') :
    s.oracle ≤ s'.oracle := by
  induction h with
  | skip => exact le_rfl
  | _ => (try simp only [St.setLoc, St.tick, St.setRaw, St.setArr, retSt] at *) <;> omega
theorem loop_inv {a b : ℕ} {S : Stmt} (ha : a < NL) (hb : b < NL) (N : ℕ) (P : ℕ → St → Prop)
    (hcond : ∀ k s, k ≤ N → P k s → (s.loc a < s.loc b ↔ k < N))
    (hbody : ∀ k, k < N → ∀ s, P k s → ∃ s', Exec Φ W procs S s s' ∧ P (k + 1) s') :
    ∀ k s, k ≤ N → P k s →
      ∃ s', P N s' ∧ Exec Φ W procs (.loop a b S) s { s' with ops := s'.ops + (N - k + 1) } := by
  intro k
  induction' h : N - k with d ih generalizing k
  · intro s hk hP
    have hkN : k = N := by omega
    subst hkN
    refine ⟨s, hP, ?_⟩
    have hc : ¬ s.loc a < s.loc b := by rw [hcond k s le_rfl hP]; omega
    have := Exec.loopF (Φ := Φ) (W := W) (procs := procs) a b S s ha hb hc
    simpa [St.tick] using this
  · intro s hk hP
    have hkN : k < N := by omega
    obtain ⟨s₁, hS, hP₁⟩ := hbody k hkN s hP
    obtain ⟨s₂, hP₂, hL⟩ := ih (k + 1) (by omega) s₁ (by omega) hP₁
    refine ⟨s₂, hP₂, ?_⟩
    have hc : s.loc a < s.loc b := (hcond k s hk hP).2 hkN
    have := Exec.loopT a b S s s₁ _ ha hb hc hS hL
    have e : N - k + 1 = (N - (k + 1) + 1) + 1 := by omega
    simpa [St.tick, e, Nat.add_assoc] using this
end rules
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section aux
variable {V : Type} {G : SimpleGraph V}
theorem enat_lt_two_iff (x : ℕ∞) : x < 2 ↔ x = 0 ∨ x = 1 := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe n =>
    have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
    rw [h2, ENat.natCast_lt_natCast]
    constructor
    · intro h
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (h | h)
      · have : n = 0 := by exact_mod_cast h
        omega
      · have : n = 1 := by exact_mod_cast h
        omega
theorem two_le_edist_iff {u v : V} : 2 ≤ G.edist u v ↔ u ≠ v ∧ ¬ G.Adj u v := by
  rw [← not_lt, enat_lt_two_iff, SimpleGraph.edist_eq_zero_iff,
    SimpleGraph.edist_eq_one_iff_adj]
  tauto
theorem edist_eq_two_iff {u v : V} :
    (2 ≤ G.edist u v ∧ G.edist u v ≤ 2) ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ ∃ b, G.Adj u b ∧ G.Adj b v := by
  rw [two_le_edist_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    have hne : G.edist u v ≠ ⊤ := by
      intro h; rw [h] at h3; exact absurd h3 (by decide)
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have h2' : 2 ≤ G.edist u v := two_le_edist_iff.2 ⟨h1, h2⟩
    have hl : p.length = 2 := by
      have e : G.edist u v = 2 := le_antisymm h3 h2'
      rw [e] at hp
      exact_mod_cast hp
    cases p with
    | nil => simp at hl
    | cons ha p =>
      cases p with
      | nil => simp at hl
      | cons hb p =>
        cases p with
        | nil => exact ⟨_, ha, hb⟩
        | cons hc p => simp at hl
  · rintro ⟨h1, h2, b, hub, hbv⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    have := SimpleGraph.edist_le (SimpleGraph.Walk.cons hub (SimpleGraph.Walk.cons hbv .nil))
    simpa using this
theorem finset_inf_eq_iff {α : Type} (T : Finset α) (f : α → ℕ∞) (x : ℕ∞) (hx : x ≠ ⊤) :
    T.inf f = x ↔ (∀ t ∈ T, x ≤ f t) ∧ ∃ t ∈ T, f t ≤ x := by
  constructor
  · intro h
    refine ⟨fun t ht => h ▸ Finset.inf_le ht, ?_⟩
    rcases T.eq_empty_or_nonempty with hT | hT
    · subst hT; simp at h; exact absurd h.symm hx
    obtain ⟨t, ht, e⟩ := Finset.exists_mem_eq_inf T hT f
    exact ⟨t, ht, by rw [← e, h]⟩
  · rintro ⟨h1, t, ht, h2⟩
    exact le_antisymm ((Finset.inf_le ht).trans h2) (Finset.le_inf h1)
theorem distSet_eq_two_iff (c : V) (T : Finset V) :
    distSet G c T = 2 ↔ c ∉ T ∧ (∀ t ∈ T, ¬ G.Adj c t) ∧ ∃ t ∈ T, ∃ b, G.Adj c b ∧ G.Adj b t := by
  unfold distSet
  rw [finset_inf_eq_iff _ _ _ (by decide)]
  constructor
  · rintro ⟨h1, t, ht, h2⟩
    have hc : c ∉ T := fun hc => ((two_le_edist_iff.1 (h1 c hc)).1 rfl)
    refine ⟨hc, fun t' ht' => (two_le_edist_iff.1 (h1 t' ht')).2, t, ht, ?_⟩
    exact (edist_eq_two_iff.1 ⟨h1 t ht, h2⟩).2.2
  · rintro ⟨hc, hadj, t, ht, b, h1, h2⟩
    refine ⟨fun t' ht' => two_le_edist_iff.2 ⟨fun e => hc (by subst e; exact ht'), hadj t' ht'⟩, t, ht, ?_⟩
    exact (edist_eq_two_iff.2 ⟨fun e => hc (by subst e; exact ht), hadj t ht, b, h1, h2⟩).2
theorem distSet_eq_one_iff (c : V) (T : Finset V) :
    distSet G c T = 1 ↔ c ∉ T ∧ ∃ t ∈ T, G.Adj c t := by
  unfold distSet
  rw [finset_inf_eq_iff _ _ _ (by decide)]
  have h1 : ∀ t, 1 ≤ G.edist c t ↔ c ≠ t := by
    intro t
    rw [Order.one_le_iff_ne_zero, Ne, SimpleGraph.edist_eq_zero_iff]
  constructor
  · rintro ⟨ha, t, ht, hb⟩
    have hc : c ∉ T := fun hc => (h1 c).1 (ha c hc) rfl
    refine ⟨hc, t, ht, ?_⟩
    rw [← SimpleGraph.edist_eq_one_iff_adj]
    exact le_antisymm hb (ha t ht)
  · rintro ⟨hc, t, ht, hadj⟩
    refine ⟨fun t' ht' => (h1 t').2 (fun e => hc (by subst e; exact ht')), t, ht, ?_⟩
    rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]
theorem distSet_ne_of_mem {c : V} {T : Finset V} (hc : c ∈ T) (k : ℕ∞) (hk : k ≠ 0) :
    distSet G c T ≠ k := by
  intro h
  have : distSet G c T ≤ G.edist c c := Finset.inf_le hc
  rw [SimpleGraph.edist_self, h] at this
  exact hk (le_antisymm this (by simp))
end aux
variable (Φ : CSP)
theorem mem_candSet {E T R : Finset (Fin Φ.m)} (c : Fin Φ.m) :
    c ∈ candSet Φ E T R ↔ c ∈ E ∧ c ∉ R ∧ distSet (Φ.depGraph E) c T = 2 := by
  unfold candSet
  rw [Finset.mem_filter]
theorem not_mem_of_candSet {E T R : Finset (Fin Φ.m)} {c : Fin Φ.m} (h : c ∈ candSet Φ E T R) :
    c ∉ T := fun hc => distSet_ne_of_mem hc 2 (by decide) ((mem_candSet Φ c).1 h).2.2
theorem reach_inv {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) :
    T ⊆ E ∧ R ⊆ E ∧ Disjoint T R ∧ c₀ ∈ T ∧ T.card ≤ Lb := by
  induction h with
  | init => simp [hc₀, hLb]
  | acc T R hn _ hlt ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hm := (candSet Φ E T R).min'_mem hn
    have hm' := (mem_candSet Φ _).1 hm
    refine ⟨Finset.insert_subset hm'.1 h1, h2, ?_, Finset.mem_insert_of_mem h4, ?_⟩
    · rw [Finset.disjoint_insert_left]; exact ⟨hm'.2.1, h3⟩
    · have := Finset.card_insert_le ((candSet Φ E T R).min' hn) T; omega
  | rej T R hn _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hm := (candSet Φ E T R).min'_mem hn
    have hm' := (mem_candSet Φ _).1 hm
    refine ⟨h1, Finset.insert_subset hm'.1 h2, ?_, h4, h5⟩
    rw [Finset.disjoint_insert_right]; exact ⟨not_mem_of_candSet Φ hm, h3⟩
theorem below_split (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (Lb : ℕ) (T R : Finset (Fin Φ.m))
    (c : Fin Φ.m) :
    Below Φ E c₀ Lb T R = Below Φ E c₀ Lb (insert c T) R ∪ Below Φ E c₀ Lb T (insert c R) ∧
    Disjoint (Below Φ E c₀ Lb (insert c T) R) (Below Φ E c₀ Lb T (insert c R)) := by
  classical
  constructor
  · ext T'
    simp only [Below, Finset.mem_union, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.disjoint_insert_right]
    by_cases hc : c ∈ T' <;> simp [hc]
  · rw [Finset.disjoint_left]
    intro T' h1 h2
    simp only [Below, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.disjoint_insert_right] at h1 h2
    exact h2.2.2.2.1 h1.2.2.1.1
theorem below_acc_empty (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (Lb : ℕ) (T R : Finset (Fin Φ.m))
    (c : Fin Φ.m) (hc : c ∉ T) (h : Lb ≤ T.card) :
    Below Φ E c₀ Lb (insert c T) R = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T' hT'
  simp only [Below, Finset.mem_filter] at hT'
  have h1 := Finset.card_le_card hT'.2.2.1
  rw [Finset.card_insert_of_notMem hc] at h1
  omega
theorem below_init (E : Finset (Fin Φ.m)) (c₀ : Fin Φ.m) (Lb : ℕ) :
    Below Φ E c₀ Lb {c₀} ∅ = (Φ.twoTrees E c₀).filter (fun T => T.card ≤ Lb) := by
  classical
  ext T'
  simp only [Below, Finset.mem_filter, Finset.singleton_subset_iff, Finset.disjoint_empty_right,
    and_true]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    unfold twoTrees at h1
    exact (Finset.mem_filter.1 h1).2.1
theorem step_eq_acc (E D T R : Finset (Fin Φ.m)) (h : (candSet Φ E T R).Nonempty)
    (hD : (candSet Φ E T R).min' h ∈ D) :
    Φ.treeStep E D (T, R) = (insert ((candSet Φ E T R).min' h) T, R) := by
  unfold CSP.treeStep
  unfold candSet at h hD ⊢
  dsimp only
  rw [dif_pos h]
  rw [if_pos hD]
theorem step_eq_rej (E D T R : Finset (Fin Φ.m)) (h : (candSet Φ E T R).Nonempty)
    (hD : (candSet Φ E T R).min' h ∉ D) :
    Φ.treeStep E D (T, R) = (T, insert ((candSet Φ E T R).min' h) R) := by
  unfold CSP.treeStep
  unfold candSet at h hD ⊢
  dsimp only
  rw [dif_pos h]
  rw [if_neg hD]
theorem step_eq_stop (E D T R : Finset (Fin Φ.m)) (h : ¬ (candSet Φ E T R).Nonempty) :
    Φ.treeStep E D (T, R) = (T, R) := by
  unfold CSP.treeStep
  unfold candSet at h
  dsimp only
  rw [dif_neg h]
theorem reach_follow {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) (D : Finset (Fin Φ.m))
    (hTD : T ⊆ D) (hRD : Disjoint R D) :
    (Φ.treeStep E D)^[T.card + R.card - 1] ({c₀}, ∅) = (T, R) := by
  induction h with
  | init => simp
  | acc T R hn hr hlt ih =>
    have hinv := reach_inv Φ hc₀ hLb hr
    have hm := (candSet Φ E T R).min'_mem hn
    have hcT := not_mem_of_candSet Φ hm
    have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨c₀, hinv.2.2.2.1⟩
    rw [Finset.card_insert_of_notMem hcT]
    have e : T.card + 1 + R.card - 1 = (T.card + R.card - 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply', ih ((Finset.subset_insert _ _).trans hTD) hRD]
    exact step_eq_acc Φ E D T R hn (hTD (Finset.mem_insert_self _ _))
  | rej T R hn hr ih =>
    have hinv := reach_inv Φ hc₀ hLb hr
    have hm := (candSet Φ E T R).min'_mem hn
    have hcR : (candSet Φ E T R).min' hn ∉ R := ((mem_candSet Φ _).1 hm).2.1
    have hT1 : 1 ≤ T.card := Finset.card_pos.2 ⟨c₀, hinv.2.2.2.1⟩
    rw [Finset.card_insert_of_notMem hcR]
    have e : T.card + (R.card + 1) - 1 = (T.card + R.card - 1) + 1 := by omega
    rw [e, Function.iterate_succ_apply',
      ih hTD (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hRD)]
    refine step_eq_rej Φ E D T R hn ?_
    exact Finset.disjoint_left.1 hRD (Finset.mem_insert_self _ _)
theorem iterate_fixed {α : Type} (f : α → α) (x : α) (hx : f x = x) (n : ℕ) : f^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hx]
theorem iterate_self_fst (E T : Finset (Fin Φ.m)) (n : ℕ) (R : Finset (Fin Φ.m)) :
    ((Φ.treeStep E T)^[n] (T, R)).1 = T := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hn : (candSet Φ E T R).Nonempty
    · rw [step_eq_rej Φ E T T R hn (not_mem_of_candSet Φ ((candSet Φ E T R).min'_mem hn))]
      exact ih _
    · rw [step_eq_stop Φ E T T R hn]; exact ih _
theorem steps_le {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) :
    T.card + R.card - 1 ≤ E.card := by
  obtain ⟨h1, h2, h3, -, -⟩ := reach_inv Φ hc₀ hLb h
  have := Finset.card_le_card (Finset.union_subset h1 h2)
  rw [Finset.card_union_of_disjoint h3] at this
  omega
theorem treeRun_split {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) (D : Finset (Fin Φ.m))
    (hTD : T ⊆ D) (hRD : Disjoint R D) :
    Φ.treeRun E c₀ D = (Φ.treeStep E D)^[E.card - (T.card + R.card - 1)] (T, R) := by
  unfold CSP.treeRun
  have hk := steps_le Φ hc₀ hLb h
  conv_lhs => rw [show E.card = (E.card - (T.card + R.card - 1)) + (T.card + R.card - 1) by omega]
  rw [Function.iterate_add_apply, reach_follow Φ hc₀ hLb h D hTD hRD]
theorem reach_tree {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) :
    Φ.Tree E c₀ T = T ∧ T ∈ Φ.twoTrees E c₀ := by
  have hinv := reach_inv Φ hc₀ hLb h
  have e : Φ.Tree E c₀ T = T := by
    unfold CSP.Tree
    rw [treeRun_split Φ hc₀ hLb h T le_rfl (disjoint_comm.1 hinv.2.2.1)]
    exact iterate_self_fst Φ E T _ R
  refine ⟨e, ?_⟩
  have := (lemma_3_2 Φ E c₀).1 T hinv.2.2.2.1 hinv.1
  rwa [e] at this
theorem mem_below_self {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) :
    T ∈ Below Φ E c₀ Lb T R := by
  classical
  have hinv := reach_inv Φ hc₀ hLb h
  unfold Below
  rw [Finset.mem_filter]
  exact ⟨(reach_tree Φ hc₀ hLb h).2, hinv.2.2.2.2, le_rfl, hinv.2.2.1⟩
theorem below_leaf {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) (hn : candSet Φ E T R = ∅) :
    Below Φ E c₀ Lb T R = {T} ∧ T ∈ Φ.twoTrees E c₀ ∧ Φ.rejected E c₀ T = R := by
  classical
  have hinv := reach_inv Φ hc₀ hLb h
  have hstop : ¬ (candSet Φ E T R).Nonempty := by rw [hn]; simp
  have hrun : ∀ D, T ⊆ D → Disjoint R D → Φ.treeRun E c₀ D = (T, R) := by
    intro D hTD hRD
    rw [treeRun_split Φ hc₀ hLb h D hTD hRD]
    exact iterate_fixed _ _ (step_eq_stop Φ E D T R hstop) _
  refine ⟨?_, (reach_tree Φ hc₀ hLb h).2, ?_⟩
  · ext T'
    rw [Finset.mem_singleton]
    constructor
    · intro hT'
      unfold Below at hT'
      rw [Finset.mem_filter] at hT'
      obtain ⟨htt, -, hsub, hdis⟩ := hT'
      have e1 := (lemma_3_2 Φ E c₀).2 T' htt
      unfold CSP.Tree at e1
      rw [hrun T' hsub (disjoint_comm.1 hdis)] at e1
      exact e1.symm
    · rintro rfl; exact mem_below_self Φ hc₀ hLb h
  · unfold CSP.rejected
    rw [hrun T le_rfl (disjoint_comm.1 hinv.2.2.1)]
theorem below_nonempty {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {Lb : ℕ} {T R : Finset (Fin Φ.m)}
    (hc₀ : c₀ ∈ E) (hLb : 1 ≤ Lb) (h : Reach Φ E c₀ Lb T R) :
    (Below Φ E c₀ Lb T R).Nonempty :=
  ⟨T, mem_below_self Φ hc₀ hLb h⟩
theorem candSet_iff {E T R : Finset (Fin Φ.m)} (hT : T ⊆ E) (c : Fin Φ.m) :
    c ∈ candSet Φ E T R ↔
      c ∈ E ∧ c ∉ R ∧ c ∉ T ∧ (∀ t ∈ T, ¬ (c ≠ t ∧ Φ.Overlap c t)) ∧
      ∃ t ∈ T, ∃ b ∈ E, (c ≠ b ∧ Φ.Overlap c b) ∧ (b ≠ t ∧ Φ.Overlap b t) := by
  rw [mem_candSet, distSet_eq_two_iff]
  simp only [CSP.depGraph]
  constructor
  · rintro ⟨hcE, hcR, hcT, hadj, t, ht, b, h1, h2⟩
    refine ⟨hcE, hcR, hcT, fun t' ht' hh => hadj t' ht' ⟨hcE, hT ht', hh⟩, t, ht, b, h1.2.1,
      h1.2.2, h2.2.2⟩
  · rintro ⟨hcE, hcR, hcT, hadj, t, ht, b, hb, h1, h2⟩
    refine ⟨hcE, hcR, hcT, fun t' ht' hh => hadj t' ht' hh.2.2, t, ht, b,
      ⟨hcE, hb, h1⟩, ⟨hb, hT ht, h2⟩⟩
theorem twoTrees_sub {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)}
    (hT : T ∈ Φ.twoTrees E c₀) : T ⊆ E ∧ c₀ ∈ T := by
  classical
  unfold twoTrees at hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  exact ⟨hT.1, hT.2.1⟩
theorem free1_eq_prog {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)}
    (hT : T ∈ Φ.twoTrees E c₀) :
    Φ.free1 E c₀ T = progFree1 Φ E T (Φ.rejected E c₀ T) := by
  classical
  have hTE := (twoTrees_sub Φ hT).1
  ext c
  simp only [CSP.free1, CSP.free, progFree1, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_union, not_or]
  rw [distSet_eq_one_iff]
  simp only [CSP.depGraph]
  constructor
  · rintro ⟨⟨hcE, hcT, hcR⟩, -, t, ht, h⟩
    exact ⟨hcE, hcT, hcR, t, ht, h.2.2⟩
  · rintro ⟨hcE, hcT, hcR, t, ht, h⟩
    exact ⟨⟨hcE, hcT, hcR⟩, hcT, t, ht, hcE, hTE ht, h⟩
theorem rejected_props {E : Finset (Fin Φ.m)} {c₀ : Fin Φ.m} {T : Finset (Fin Φ.m)}
    (hT : T ∈ Φ.twoTrees E c₀) :
    Φ.rejected E c₀ T ⊆ E ∧ Disjoint T (Φ.rejected E c₀ T) ∧ T ⊆ E ∧ c₀ ∈ T := by
  classical
  obtain ⟨hTE, hc₀⟩ := twoTrees_sub Φ hT
  have key : ∀ n, ((Φ.treeStep E T)^[n] ({c₀}, ∅)).2 ⊆ E ∧
      Disjoint T ((Φ.treeStep E T)^[n] ({c₀}, ∅)).2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (Φ.treeStep E T)^[n] ({c₀}, ∅) = st at ih ⊢
      obtain ⟨A, B⟩ := st
      obtain ⟨h1, h2⟩ := ih
      dsimp only at h1 h2 ⊢
      by_cases hn : (candSet Φ E A B).Nonempty
      · have hm := (mem_candSet Φ _).1 ((candSet Φ E A B).min'_mem hn)
        by_cases hD : (candSet Φ E A B).min' hn ∈ T
        · rw [step_eq_acc Φ E T A B hn hD]; exact ⟨h1, h2⟩
        · rw [step_eq_rej Φ E T A B hn hD]
          refine ⟨Finset.insert_subset hm.1 h1, ?_⟩
          rw [Finset.disjoint_insert_right]; exact ⟨hD, h2⟩
      · rw [step_eq_stop Φ E T A B hn]; exact ⟨h1, h2⟩
  exact ⟨(key _).1, (key _).2, hTE, hc₀⟩
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
section Bnd
variable (Φ : CSP)
theorem Bnd.mem_twoTrees (E T : Finset (Fin Φ.m)) (c : Fin Φ.m) :
    T ∈ Φ.twoTrees E c ↔ T ⊆ E ∧ c ∈ T ∧ IsTwoTree (Φ.depGraph E) T := by
  unfold CSP.twoTrees
  simp [Finset.mem_filter, Finset.mem_powerset]
theorem Bnd.dsub_le (E : Finset (Fin Φ.m)) : Φ.Dsub E ≤ Φ.Dmax := by
  classical
  unfold CSP.Dmax CSP.Dsub
  apply Finset.sup_le
  intro c _
  refine le_trans ?_ (Finset.le_sup (f := fun c => (Φ.nbr Finset.univ c).card) (Finset.mem_univ c))
  apply Finset.card_le_card
  unfold CSP.nbr
  exact Finset.filter_subset_filter _ (Finset.subset_univ E)
theorem Bnd.degree_le (E : Finset (Fin Φ.m)) [(Φ.depGraph E).LocallyFinite] (u : Fin Φ.m) :
    (Φ.depGraph E).degree u ≤ Φ.Dmax := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (Finset.card_le_card (t := Φ.nbr Finset.univ u) ?_) ?_
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    unfold CSP.nbr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv.2.2.1.symm, hv.2.2.2⟩
  · unfold CSP.Dmax CSP.Dsub
    exact Finset.le_sup (f := fun c => (Φ.nbr Finset.univ c).card) (Finset.mem_univ u)
theorem Bnd.count_le (E : Finset (Fin Φ.m)) (c : Fin Φ.m) (s : ℕ) :
    ((Φ.twoTrees E c).filter (fun T => T.card = s)).card ≤ (3 * (Φ.Dmax + 1) ^ 2) ^ (s - 1) := by
  classical
  have h := corollary_2_6 (Φ.depGraph E) Φ.Dmax (Bnd.degree_le Φ E) c s
  have hsub : (((Φ.twoTrees E c).filter (fun T => T.card = s)) : Set (Finset (Fin Φ.m))) ⊆
      {S : Finset (Fin Φ.m) | c ∈ S ∧ S.card = s ∧ IsTwoTree (Φ.depGraph E) S} := by
    intro T hT
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hT ⊢
    rw [Bnd.mem_twoTrees] at hT
    exact ⟨hT.1.2.1, hT.2, hT.1.2.2⟩
  have h1 : (((Φ.twoTrees E c).filter (fun T => T.card = s)).card : ℝ) ≤
      (Real.exp 1 * (Φ.Dmax : ℝ) ^ 2) ^ (s - 1) := by
    rw [← Set.ncard_coe_finset]
    exact le_trans (by exact_mod_cast Set.ncard_le_ncard hsub h.1) h.2
  have h2 : (Real.exp 1 * (Φ.Dmax : ℝ) ^ 2) ^ (s - 1) ≤
      (((3 * (Φ.Dmax + 1) ^ 2) ^ (s - 1) : ℕ) : ℝ) := by
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have he := Real.exp_one_lt_d9
    have hD : (0 : ℝ) ≤ (Φ.Dmax : ℝ) := by positivity
    have : (Φ.Dmax : ℝ) ^ 2 ≤ ((Φ.Dmax : ℝ) + 1) ^ 2 := by gcongr; linarith
    nlinarith [sq_nonneg (Φ.Dmax : ℝ)]
  exact_mod_cast h1.trans h2
theorem Bnd.free1_le (E T : Finset (Fin Φ.m)) (c : Fin Φ.m) (hT : T ∈ Φ.twoTrees E c) :
    (Φ.free1 E c T).card ≤ Φ.Dmax * T.card := by
  have h := free1_card_sharp Φ E T c hT
  have hd := Bnd.dsub_le Φ E
  have hc : 1 ≤ T.card := Finset.card_pos.2 ⟨c, ((Bnd.mem_twoTrees Φ E T c).1 hT).2.1⟩
  have hd' : (Φ.Dsub E : ℤ) ≤ Φ.Dmax := by exact_mod_cast hd
  have hc' : (1 : ℤ) ≤ T.card := by exact_mod_cast hc
  have : ((Φ.free1 E c T).card : ℤ) ≤ Φ.Dmax * T.card := by nlinarith
  exact_mod_cast this
theorem Bnd.leafAsg_le (E T : Finset (Fin Φ.m)) (c : Fin Φ.m) (hT : T ∈ Φ.twoTrees E c) :
    leafAsg Φ E c T ≤ (Φ.qmax ^ Φ.kmax) ^ ((Φ.Dmax + 1) * T.card) := by
  obtain ⟨v, -⟩ := Φ.scope_nonempty c
  have hq : 1 ≤ Φ.qmax :=
    le_trans (by have := Φ.two_le_q v; omega) (Finset.le_sup (f := Φ.q) (Finset.mem_univ v))
  unfold leafAsg leafVars
  refine le_trans (Finset.prod_le_pow_card _ _ Φ.qmax
    (fun v _ => Finset.le_sup (f := Φ.q) (Finset.mem_univ v))) ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ hq
  refine le_trans Finset.card_biUnion_le ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ Φ.kmax
    (fun c _ => Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ c))) ?_
  rw [smul_eq_mul]
  have h1 := Finset.card_union_le T (Φ.free1 E c T)
  have h2 := Bnd.free1_le Φ E T c hT
  have : (T ∪ Φ.free1 E c T).card ≤ (Φ.Dmax + 1) * T.card := by nlinarith
  calc (T ∪ Φ.free1 E c T).card * Φ.kmax ≤ ((Φ.Dmax + 1) * T.card) * Φ.kmax := by gcongr
    _ = Φ.kmax * ((Φ.Dmax + 1) * T.card) := by ring
end Bnd
theorem Bnd.key (B s : ℕ) (hB : 1 ≤ B) (hs : 1 ≤ s) :
    6 * (2 ^ s * (3 * B ^ 2) ^ (s - 1)) * (s * B ^ 2) ≤ (64 * B ^ 4) ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have ht : t + 1 ≤ 2 ^ (t + 1) := (Nat.lt_two_pow_self).le
  have hB2 : 24 * B ^ 2 ≤ 64 * B ^ 4 := by nlinarith [Nat.one_le_pow 2 B hB]
  have hB3 : 12 * B ^ 2 ≤ 64 * B ^ 4 := by omega
  calc 6 * (2 ^ (t + 1) * (3 * B ^ 2) ^ t) * ((t + 1) * B ^ 2)
      ≤ 6 * (2 ^ (t + 1) * (3 * B ^ 2) ^ t) * (2 ^ (t + 1) * B ^ 2) := by gcongr
    _ = 24 * B ^ 2 * (2 ^ t * 2 ^ t * 3 ^ t * (B ^ 2) ^ t) := by ring
    _ = 24 * B ^ 2 * (12 * B ^ 2) ^ t := by
        rw [mul_pow (12 : ℕ), show (12 : ℕ) = 2 * 2 * 3 by norm_num, mul_pow, mul_pow]
    _ ≤ (64 * B ^ 4) * (64 * B ^ 4) ^ t := Nat.mul_le_mul hB2 (Nat.pow_le_pow_left hB3 t)
    _ = (64 * B ^ 4) ^ (t + 1) := by ring
theorem Bnd.abstract (c u Y0 P0 Q a b r : ℕ) (hK : 6 * c * u ≤ Y0) (hu : 1 ≤ u) (hQ : 1 ≤ Q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r ≤ P0) :
    2 * c * (P0 * a + u * (P0 * Q * b + r)) ≤ P0 * Q * (Y0 * a * b) := by
  have h6 : 6 * c ≤ Y0 := le_trans (by nlinarith) hK
  have h1 : 6 * c * (P0 * a) ≤ Y0 * (P0 * a) := Nat.mul_le_mul_right _ h6
  have h2 : 6 * c * u * (P0 * Q * b) ≤ Y0 * (P0 * Q * b) := Nat.mul_le_mul_right _ hK
  have h3 : 6 * c * u * r ≤ Y0 * P0 := Nat.mul_le_mul hK hr
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQb : 1 ≤ Q * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQab : 1 ≤ Q * a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : Y0 * (P0 * a) ≤ Y0 * (P0 * a) * (Q * b) := Nat.le_mul_of_pos_right _ hQb
  have h5 : Y0 * (P0 * Q * b) ≤ Y0 * (P0 * Q * b) * a := Nat.le_mul_of_pos_right _ ha
  have h7 : Y0 * P0 ≤ Y0 * P0 * (Q * a * b) := Nat.le_mul_of_pos_right _ hQab
  nlinarith
theorem Bnd.geom (X : ℕ → ℕ) (M : ℕ) :
    ∀ n, (∀ s, 1 ≤ s → s ≤ n → 2 ^ (s + 1) * X s ≤ M) → 2 * ∑ s ∈ Finset.Icc 1 n, X s ≤ M := by
  have key : ∀ n, (∀ s, 1 ≤ s → s ≤ n → 2 ^ (s + 1) * X s ≤ M) →
      2 ^ (n + 1) * ∑ s ∈ Finset.Icc 1 n, X s + M ≤ M * 2 ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      have hn := ih (fun s h1 h2 => h s h1 (by omega))
      have hx := h (n + 1) (by omega) le_rfl
      rw [Finset.sum_Icc_succ_top (by omega)]
      have e1 : 2 ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
      have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e1] at hx ⊢
      rw [e2] at hn ⊢
      generalize 2 ^ n = p at *
      generalize ∑ s ∈ Finset.Icc 1 n, X s = S at *
      nlinarith
  intro n h
  have := key n h
  have hp : 0 < 2 ^ n := by positivity
  have : 2 * (∑ s ∈ Finset.Icc 1 n, X s) * 2 ^ n ≤ M * 2 ^ n := by
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e] at this; nlinarith
  exact Nat.le_of_mul_le_mul_right this hp
theorem Bnd.summand (m P0 Q B L s : ℕ) (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hs1 : 1 ≤ s)
    (hsL : s ≤ L + 1) (hP : 256 * (m + 1) ≤ P0) :
    2 ^ (s + 1) * ((3 * B ^ 2) ^ (s - 1) * (P0 * Q ^ (B * s) +
      B ^ 2 * s * (P0 * Q * (64 * B ^ 4 * Q ^ B) ^ (L + 1 - s) + 256 * (m + 1)))) ≤
      P0 * Q * (64 * B ^ 4 * Q ^ B) ^ (L + 1) := by
  have hK := Bnd.key B s hB hs1
  have hu : 1 ≤ s * B ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have ha : 1 ≤ Q ^ (B * s) := Nat.one_le_pow _ _ hQ
  have hb : 1 ≤ (64 * B ^ 4 * Q ^ B) ^ (L + 1 - s) :=
    Nat.one_le_pow _ _ (Nat.one_le_iff_ne_zero.2 (by positivity))
  have h := Bnd.abstract (2 ^ s * (3 * B ^ 2) ^ (s - 1)) (s * B ^ 2) ((64 * B ^ 4) ^ s) P0 Q
    (Q ^ (B * s)) ((64 * B ^ 4 * Q ^ B) ^ (L + 1 - s)) (256 * (m + 1)) hK hu hQ ha hb hP
  have eY : (64 * B ^ 4 * Q ^ B) ^ (L + 1) =
      (64 * B ^ 4) ^ s * Q ^ (B * s) * (64 * B ^ 4 * Q ^ B) ^ (L + 1 - s) := by
    rw [← Nat.add_sub_cancel' hsL, pow_add, Nat.add_sub_cancel_left, mul_pow, ← pow_mul]
  rw [eY]
  calc _ = 2 * (2 ^ s * (3 * B ^ 2) ^ (s - 1)) * (P0 * Q ^ (B * s) + s * B ^ 2 *
        (P0 * Q * (64 * B ^ 4 * Q ^ B) ^ (L + 1 - s) + 256 * (m + 1))) := by ring
    _ ≤ _ := h
theorem costBound : CostBound := by
  intro Φ L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro E c
  obtain ⟨v, -⟩ := Φ.scope_nonempty c
  have hq2 : 2 ≤ Φ.qmax := (Φ.two_le_q v).trans (Finset.le_sup (f := Φ.q) (Finset.mem_univ v))
  have hk1 : 1 ≤ Φ.kmax := le_trans (Finset.card_pos.2 (Φ.scope_nonempty c))
    (Finset.le_sup (f := fun c => (Φ.scope c).card) (Finset.mem_univ c))
  have hQ2 : 2 ≤ Φ.qmax ^ Φ.kmax := le_trans hq2 (Nat.le_self_pow (by omega) _)
  have hr : 256 * (Φ.m + 1) ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) := by
    have h1 : Φ.m + 1 ≤ (Φ.m + Φ.n + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  have hA : 2 * (256 * (Φ.m + 1)) ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * Φ.qmax ^ Φ.kmax := by
    nlinarith
  have hY1 : 1 ≤ 64 * (Φ.Dmax + 1) ^ 4 * (Φ.qmax ^ Φ.kmax) ^ (Φ.Dmax + 1) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  cases L with
  | zero =>
    rw [costR.eq_1]
    simp only [pow_zero, mul_one]
    omega
  | succ L =>
    rw [costR.eq_2]
    have hM : 2 * (256 * (Φ.m + 1)) ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * Φ.qmax ^ Φ.kmax *
        (64 * (Φ.Dmax + 1) ^ 4 * (Φ.qmax ^ Φ.kmax) ^ (Φ.Dmax + 1)) ^ (L + 1) :=
      le_trans hA (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hY1))
    set P0 := 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) with hP0
    set Q := Φ.qmax ^ Φ.kmax with hQ
    set B := Φ.Dmax + 1 with hB
    set Y := 64 * B ^ 4 * Q ^ B with hY
    set S := (Φ.twoTrees E c).filter (fun T => T.card ≤ L + 1) with hS
    set r := 256 * (Φ.m + 1) with hr'
    let G : ℕ → ℕ := fun s => P0 * Q ^ (B * s) + B ^ 2 * s * (P0 * Q * Y ^ (L + 1 - s) + r)
    refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum (g := fun T => G T.card) ?h1) r) ?h2
    case h1 =>
      intro T hT
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      have hcT : c ∈ T := ((Bnd.mem_twoTrees Φ E T c).1 hT1).2.1
      have hc : 0 < T.card := Finset.card_pos.2 ⟨c, hcT⟩
      simp only [hc, ↓reduceIte, G]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ (Bnd.leafAsg_le Φ E T c hT1)) ?_
      refine le_trans (Finset.sum_le_sum (fun j _ => Nat.add_le_add_right
        (ih (L + 1 - T.card) (by omega) _ _) _)) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      apply Nat.mul_le_mul_right
      have h1 := tested_card_bound Φ E T c hT1
      have h2 : Φ.Dmax ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
      unfold CSP.ell
      exact le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hmaps : ∀ T ∈ S, T.card ∈ Finset.Icc 1 (L + 1) := by
      intro T hT
      obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
      have hcT : c ∈ T := ((Bnd.mem_twoTrees Φ E T c).1 hT1).2.1
      have hc : 0 < T.card := Finset.card_pos.2 ⟨c, hcT⟩
      exact Finset.mem_Icc.2 ⟨hc, hT2⟩
    have step2 : ∑ T ∈ S, G T.card ≤
        ∑ s ∈ Finset.Icc 1 (L + 1), (3 * B ^ 2) ^ (s - 1) * G s := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_le_sum
      intro s _
      rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.1 hT).2]), Finset.sum_const,
        smul_eq_mul]
      apply Nat.mul_le_mul_right
      refine le_trans (Finset.card_le_card ?_) (Bnd.count_le Φ E c s)
      intro T hT
      simp only [S, Finset.mem_filter] at hT ⊢
      exact ⟨hT.1.1, hT.2⟩
    have step3 := Bnd.geom (fun s => (3 * B ^ 2) ^ (s - 1) * G s) (P0 * Q * Y ^ (L + 1)) (L + 1)
      (fun s h1 h2 => Bnd.summand Φ.m P0 Q B L s (by omega) (by omega) h1 h2 hr)
    have hsum := Nat.add_le_add_left step2 r
    refine le_trans hsum ?_
    omega
end CountingLLL.DetCount.HL
end

section
set_option autoImplicit false
namespace CountingLLL.DetCount.HL
open CountingLLL.DetCount CSP
namespace ArithAux
theorem pw {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right (by norm_num) hab)
theorem add3_pw {x y z a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) (hz : z ≤ 2 ^ a) :
    x + y + z ≤ 2 ^ (a + 2) := by
  rw [pow_add]; norm_num; omega
theorem add2_pw {x y a : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) : x + y ≤ 2 ^ (a + 1) := by
  rw [pow_succ]; omega
theorem mul_pw {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy
theorem pow_pw {x a : ℕ} (hx : x ≤ 2 ^ a) (e : ℕ) : x ^ e ≤ 2 ^ (a * e) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx e
theorem self_pw (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
theorem one_pw (a : ℕ) : 1 ≤ 2 ^ a := Nat.one_le_two_pow
theorem core (m n k q D l β s K cm Lt : ℕ) (hβ : 1 ≤ β) (hl : 1 ≤ l) (hk : 2 ≤ k) (hD : 1 ≤ D)
    (hn : n ≤ 2 ^ (β + 1)) (hm : m ≤ 2 ^ (β + 2)) (hs : s ≤ β + 1) (hq : q ≤ 2 ^ (l + 1))
    (hLt : Lt = 10 * (s + Nat.log2 (m + 1) + 6))
    (hcm : cm ≤ 256 * (m + n + 2) ^ 4 * (k + 1) * q ^ k *
      (64 * (D + 1) ^ 4 * (q ^ k) ^ (D + 1)) ^ Lt) :
    K * ((256 * (m + n + 2) ^ 3 * (k + 1) + 64 * (Lt + 4) + m * (cm + 256 * (m + 1))) + 1) *
      ((m + n + 1) * (cm + q + 2) + Nat.size ((Lt + 4) * (m + n + 4) ^ 4) + 1) ^ 2
      ≤ 2 ^ ((K + 10000) * (β * (l * k * D))) ∧
    256 * (m + n + 2) ^ 3 * (k + 1) + 64 * (Lt + 4) + m * (cm + 256 * (m + 1))
      ≤ 2 ^ (10000 * (β * (l * k * D))) := by
  have hlk : l * k ≤ l * k * D := Nat.le_mul_of_pos_right _ hD
  have hkD : k * D ≤ l * k * D := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hl
  have hkkD : k ≤ k * D := Nat.le_mul_of_pos_right _ hD
  have hDkD : 2 * D ≤ k * D := Nat.mul_le_mul_right _ hk
  have hll : l * 2 ≤ l * k := Nat.mul_le_mul_left _ hk
  generalize hw : l * k * D = w at hlk hkD
  have hw2 : 2 ≤ w := by omega
  have hβu : β ≤ β * w := Nat.le_mul_of_pos_right _ (by omega)
  have hwu : w ≤ β * w := Nat.le_mul_of_pos_left _ (by omega)
  have hl1k : (l + 1) * k ≤ 2 * w := by rw [Nat.add_mul]; omega
  have hY3 : (l + 1) * k * (D + 1) ≤ 4 * w := by
    have : (l + 1) * k * (D + 1) = l * k * D + l * k + k * D + k := by ring
    rw [this, hw]; omega
  generalize hu : β * w = u at hβu hwu
  have h2b : 4 ≤ 2 ^ (β + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : m + n + 4 ≤ 2 ^ (5 * u) := by
    have e1 : 2 ^ (β + 2) = 2 * 2 ^ (β + 1) := by rw [pow_succ]; ring
    have e2 : 2 ^ (β + 4) = 8 * 2 ^ (β + 1) := by
      rw [show β + 4 = (β + 1) + 3 by omega, pow_add]; ring
    exact pw (show m + n + 4 ≤ 2 ^ (β + 4) by omega) (by omega)
  have hlog : Nat.log2 (m + 1) ≤ β + 2 := by
    have : Nat.log2 (m + 1) < β + 3 := by
      rw [Nat.log2_lt (by omega)]
      have : 2 ^ (β + 3) = 2 * 2 ^ (β + 2) := by rw [pow_succ]; ring
      have : 2 ^ (β + 2) = 2 * 2 ^ (β + 1) := by rw [pow_succ]; ring
      omega
    omega
  have hLtb : Lt ≤ 110 * β := by omega
  have hk1 : k + 1 ≤ 2 ^ u := pw (Nat.lt_two_pow_self (n := k)) (by omega)
  have hqk : q ^ k ≤ 2 ^ (2 * u) := by
    have := pow_pw hq k
    exact pw this (by nlinarith)
  have hY : 64 * (D + 1) ^ 4 * (q ^ k) ^ (D + 1) ≤ 2 ^ (11 * w) := by
    have h64 : 64 ≤ 2 ^ 6 := by norm_num
    have hD4 : (D + 1) ^ 4 ≤ 2 ^ ((D + 1) * 4) := pow_pw (self_pw (D + 1)) 4
    have hQ : (q ^ k) ^ (D + 1) ≤ 2 ^ ((l + 1) * k * (D + 1)) := by
      rw [← pow_mul]; exact pow_pw hq _ |>.trans_eq (by ring_nf)
    exact pw (mul_pw (mul_pw h64 hD4) hQ) (by omega)
  have hYL : (64 * (D + 1) ^ 4 * (q ^ k) ^ (D + 1)) ^ Lt ≤ 2 ^ (1210 * u) := by
    refine pw (pow_pw hY Lt) ?_
    calc 11 * w * Lt ≤ 11 * w * (110 * β) := Nat.mul_le_mul_left _ hLtb
      _ = 1210 * u := by rw [← hu]; ring
  have hN4 : (m + n + 2) ^ 4 ≤ 2 ^ (5 * u * 4) := pow_pw (le_trans (by omega) hN) 4
  have hu2 : 2 ≤ u := by omega
  have h256 : 256 ≤ 2 ^ 8 := by norm_num
  have hcm' : cm ≤ 2 ^ (1300 * u) := by
    refine hcm.trans (pw (mul_pw (mul_pw (mul_pw (mul_pw h256 hN4) hk1) hqk) hYL) ?_)
    omega
  have hLt4 : Lt + 4 ≤ 2 ^ (114 * u) := pw (self_pw _) (by omega)
  have hN4' : (m + n + 4) ^ 4 ≤ 2 ^ (5 * u * 4) := pow_pw hN 4
  have hsz : Nat.size ((Lt + 4) * (m + n + 4) ^ 4) ≤ 2 ^ (1300 * u) := by
    refine pw ((Nat.size_le.2 Nat.lt_two_pow_self).trans (mul_pw hLt4 hN4')) ?_
    omega
  have hq' : q ≤ 2 ^ (1300 * u) := pw hq (by omega)
  have h2 : 2 ≤ 2 ^ (1300 * u) := pw (show 2 ≤ 2 ^ 1 by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ (1306 * u + 2) := one_pw _
  have hcb : (m + n + 1) * (cm + q + 2) + Nat.size ((Lt + 4) * (m + n + 4) ^ 4) + 1 ≤
      2 ^ (1310 * u) := by
    have hA : (m + n + 1) * (cm + q + 2) ≤ 2 ^ (1306 * u + 2) :=
      pw (mul_pw (show m + n + 1 ≤ 2 ^ (5 * u) by omega) (add3_pw hcm' hq' h2)) (by omega)
    exact pw (add3_pw hA (pw hsz (by omega)) h1) (by omega)
  have hmo : 256 * (m + n + 2) ^ 3 * (k + 1) + 64 * (Lt + 4) + m * (cm + 256 * (m + 1))
      ≤ 2 ^ (1320 * u) := by
    have hN3 : (m + n + 2) ^ 3 ≤ 2 ^ (5 * u * 3) := pow_pw (le_trans (by omega) hN) 3
    have t1 := mul_pw (mul_pw h256 hN3) hk1
    have t2 := mul_pw (show 64 ≤ 2 ^ 6 by norm_num) hLt4
    have t3 : m * (cm + 256 * (m + 1)) ≤ 2 ^ (5 * u + (1300 * u + 1)) := by
      refine mul_pw (show m ≤ 2 ^ (5 * u) by omega) (add2_pw hcm' ?_)
      exact pw (mul_pw h256 (show m + 1 ≤ 2 ^ (5 * u) by omega)) (by omega)
    exact pw (add3_pw (pw t1 (show 8 + 5 * u * 3 + u ≤ 1306 * u + 1 by omega))
      (pw t2 (show 6 + 114 * u ≤ 1306 * u + 1 by omega)) (pw t3 (by omega))) (by omega)
  refine ⟨?_, pw hmo (by omega)⟩
  have hKu : K ≤ K * u := Nat.le_mul_of_pos_right _ (by omega)
  have hmo1 := add2_pw hmo (one_pw _)
  have := mul_pw (mul_pw (show K ≤ 2 ^ K from self_pw K) hmo1) (pow_pw hcb 2)
  refine pw this ?_
  rw [Nat.add_mul]
  omega
theorem m_le (Φ : CSP) : Φ.m ≤ Φ.n * (Φ.Dmax + 1) := by
  classical
  let f : Fin Φ.m → Fin Φ.n := fun c => (Φ.scope_nonempty c).choose
  have hf : ∀ c, f c ∈ Φ.scope c := fun c => (Φ.scope_nonempty c).choose_spec
  have h := Finset.card_le_mul_card_image (s := (Finset.univ : Finset (Fin Φ.m))) (f := f)
    (Φ.Dmax + 1) ?_
  · simp only [Finset.card_univ, Fintype.card_fin] at h
    calc Φ.m ≤ _ := h
      _ ≤ (Φ.Dmax + 1) * Φ.n :=
          Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (Finset.univ.image f))
      _ = _ := Nat.mul_comm _ _
  · intro a ha
    obtain ⟨c0, -, rfl⟩ := Finset.mem_image.1 ha
    have hsub : Finset.univ.filter (fun x => f x = f c0) ⊆ insert c0 (Φ.nbr Finset.univ c0) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_cases hcc : c = c0
      · simp [hcc]
      · apply Finset.mem_insert_of_mem
        simp only [CSP.nbr, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hcc, ?_⟩
        unfold CSP.Overlap
        rw [Finset.not_disjoint_iff]
        exact ⟨f c0, hf c0, by rw [← hc]; exact hf c⟩
    calc _ ≤ (insert c0 (Φ.nbr Finset.univ c0)).card := Finset.card_le_card hsub
      _ ≤ (Φ.nbr Finset.univ c0).card + 1 := Finset.card_insert_le _ _
      _ ≤ Φ.Dmax + 1 := by
        have : (Φ.nbr Finset.univ c0).card ≤ Φ.Dmax :=
          Finset.le_sup (f := fun c => (Φ.nbr Finset.univ c).card) (Finset.mem_univ c0)
        omega
theorem kmax_le (Φ : CSP) : Φ.kmax ≤ Φ.n :=
  Finset.sup_le fun c _ => (Finset.card_le_univ _).trans (by simp)
theorem costMax_le (hB : CostBound) (Φ : CSP) (Lt : ℕ) :
    costMax Φ Lt ≤ 256 * (Φ.m + Φ.n + 2) ^ 4 * (Φ.kmax + 1) * Φ.qmax ^ Φ.kmax *
        (64 * (Φ.Dmax + 1) ^ 4 * (Φ.qmax ^ Φ.kmax) ^ (Φ.Dmax + 1)) ^ Lt := by
  unfold costMax
  apply Finset.sup_le; intro L hL
  apply Finset.sup_le; intro E _
  apply Finset.sup_le; intro c _
  refine (hB Φ L E c).trans ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right
  · have : 0 < 64 * (Φ.Dmax + 1) ^ 4 * (Φ.qmax ^ Φ.kmax) ^ (Φ.Dmax + 1) := by
      have : 0 < Φ.qmax ^ Φ.kmax := by
        rcases Nat.eq_zero_or_pos Φ.qmax with h | h
        · rcases Nat.eq_zero_or_pos Φ.kmax with h' | h'
          · simp [h']
          · exfalso
            obtain ⟨c⟩ : Nonempty (Fin Φ.m) := by
              by_contra hc; simp at hc
              have : Φ.kmax = 0 := by
                unfold CSP.kmax; rw [Finset.univ_eq_empty_iff.2 (by simpa using hc)]; rfl
              omega
            obtain ⟨v, -⟩ := Φ.scope_nonempty c
            have := Φ.two_le_q v
            have : Φ.q v ≤ Φ.qmax := Finset.le_sup (f := Φ.q) (Finset.mem_univ v)
            omega
        · positivity
      positivity
    omega
  · have := Finset.mem_range.1 hL; omega
theorem prec_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    (2 : ℝ) ^ (precisionCode ε - 1) ≤ 1 / ε := by
  have hε : 1 < 1 / ε := by rw [lt_div_iff₀ h0]; linarith
  have hx : 0 < Real.logb 2 (1 / ε) := Real.logb_pos (by norm_num) hε
  have hc : ((precisionCode ε - 1 : ℕ) : ℝ) ≤ Real.logb 2 (1 / ε) := by
    unfold precisionCode
    rcases le_total 1 ⌈Real.logb 2 (1 / ε)⌉₊ with h | h
    · rw [max_eq_right h, Nat.cast_sub h]
      have := Nat.ceil_lt_add_one (R := ℝ) hx.le (a := Real.logb 2 (1 / ε))
      push_cast; linarith
    · rw [max_eq_left h, Nat.sub_self, Nat.cast_zero]; exact hx.le
  calc (2 : ℝ) ^ (precisionCode ε - 1) = (2 : ℝ) ^ (((precisionCode ε - 1 : ℕ)) : ℝ) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ Real.logb 2 (1 / ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
theorem real_fin {x c β w : ℕ} {base : ℝ} (hx : x ≤ 2 ^ (c * (β * w)))
    (hbase : (2 : ℝ) ^ β ≤ base) (E : ℝ) (hE : ((c * w : ℕ) : ℝ) ≤ E) : (x : ℝ) ≤ base ^ E := by
  have h1 : (1 : ℝ) ≤ base := le_trans (one_le_pow₀ (by norm_num)) hbase
  calc (x : ℝ) ≤ ((2 ^ (c * (β * w)) : ℕ) : ℝ) := by exact_mod_cast hx
    _ = ((2 : ℝ) ^ β) ^ (c * w) := by
        push_cast; rw [← pow_mul]; congr 1; ring
    _ ≤ base ^ (c * w) := pow_le_pow_left₀ (by positivity) hbase _
    _ = base ^ ((c * w : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ base ^ E := Real.rpow_le_rpow_of_exponent_le h1 hE
end ArithAux
theorem arithOK (hB : CostBound) : ArithOK := by
  intro K
  refine ⟨2 * ((K : ℝ) + 10000), by positivity, ?_⟩
  intro Φ hst _ ε hε0 hε1
  obtain ⟨hq2, hk2, hD1⟩ := hst
  have hkn := ArithAux.kmax_le Φ
  have hmle := ArithAux.m_le Φ
  have hs1 : 1 ≤ precisionCode ε := le_max_left _ _
  have hpr := ArithAux.prec_le ε hε0 hε1
  generalize precisionCode ε = s at hs1 hpr ⊢
  generalize hLt : topBudget Φ s = Lt
  have hLt' : Lt = 10 * (s + Nat.log2 (Φ.m + 1) + 6) := hLt.symm
  have hp1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hnD : Φ.n ≤ Φ.n * Φ.Dmax := Nat.le_mul_of_pos_right _ hD1
  have hnDB : Φ.n * Φ.Dmax ≤ Φ.n * Φ.Dmax * 2 ^ (s - 1) := Nat.le_mul_of_pos_right _ hp1
  have hDB : Φ.Dmax ≤ Φ.n * Φ.Dmax :=
    Nat.le_mul_of_pos_left _ (by omega : 0 < Φ.n)
  have hpB : 2 ^ (s - 1) ≤ Φ.n * Φ.Dmax * 2 ^ (s - 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hD1)
  have hBreal : ((Φ.n * Φ.Dmax * 2 ^ (s - 1) : ℕ) : ℝ) ≤ (Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε := by
    push_cast
    calc (Φ.n : ℝ) * Φ.Dmax * 2 ^ (s - 1) ≤ (Φ.n : ℝ) * Φ.Dmax * (1 / ε) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = _ := by ring
  generalize Φ.n * Φ.Dmax * 2 ^ (s - 1) = B at hnDB hpB hBreal
  have hB2 : 2 ≤ B := by omega
  have hBlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  have hβ1 : 1 ≤ Nat.log 2 B := Nat.log_pos (by norm_num) hB2
  have hβB : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  generalize Nat.log 2 B = β at hBlt hβ1 hβB
  have hl1 : 1 ≤ Nat.log 2 Φ.qmax := Nat.log_pos (by norm_num) hq2
  have hq : Φ.qmax ≤ 2 ^ (Nat.log 2 Φ.qmax + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hlq : 2 ^ Nat.log 2 Φ.qmax ≤ Φ.qmax := Nat.pow_log_le_self 2 (by omega)
  generalize Nat.log 2 Φ.qmax = l at hl1 hq hlq
  have hs : s ≤ β + 1 := by
    have : s - 1 < β + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt hpB hBlt)
    omega
  have hm : Φ.m ≤ 2 ^ (β + 2) := by
    have e : 2 ^ (β + 2) = 2 * 2 ^ (β + 1) := by rw [pow_succ]; ring
    have : Φ.n * (Φ.Dmax + 1) = Φ.n * Φ.Dmax + Φ.n := by ring
    omega
  obtain ⟨h1, h2⟩ := ArithAux.core Φ.m Φ.n Φ.kmax Φ.qmax Φ.Dmax l β s K (costMax Φ Lt) Lt
    hβ1 hl1 hk2 hD1 (by omega) hm hs hq hLt' (ArithAux.costMax_le hB Φ Lt)
  have hbase : (2 : ℝ) ^ β ≤ (Φ.n : ℝ) * (Φ.Dmax : ℝ) / ε := by
    have : ((2 ^ β : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hβB
    push_cast at this
    exact this.trans hBreal
  have hlog : (l : ℝ) ≤ 2 * Real.log Φ.qmax := by
    have : (l : ℝ) * Real.log 2 ≤ Real.log Φ.qmax := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hlq)
    nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hE : ∀ c : ℕ, c ≤ K + 10000 → ((c * (l * Φ.kmax * Φ.Dmax) : ℕ) : ℝ) ≤
      2 * ((K : ℝ) + 10000) * Φ.kmax * Φ.Dmax * Real.log Φ.qmax := by
    intro c hc
    have hc' : (c : ℝ) ≤ (K : ℝ) + 10000 := by exact_mod_cast hc
    have hA : (l : ℝ) * Φ.kmax * Φ.Dmax ≤ (2 * Real.log Φ.qmax) * Φ.kmax * Φ.Dmax := by
      gcongr
    push_cast
    calc (c : ℝ) * (l * Φ.kmax * Φ.Dmax)
        ≤ ((K : ℝ) + 10000) * ((2 * Real.log Φ.qmax) * Φ.kmax * Φ.Dmax) :=
          mul_le_mul hc' hA (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · exact ArithAux.real_fin (x := K * (mainOps Φ Lt + 1) * (capBits Φ Lt + 1) ^ 2) h1 hbase _
      (hE _ le_rfl)
  · exact ArithAux.real_fin (x := mainOps Φ Lt) h2 hbase _ (hE _ (by omega))
end CountingLLL.DetCount.HL
end


