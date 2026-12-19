-- Prove2me | Definitions.hex_f7.hex_c8.Def_MBFM511_C2
-- name    : MBFM511_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T05:14:56.937491+00:00
-- url     : https://prove2.me/theorems/f7c8de72-eac1-5e06-81bc-6e8286710412
-- title:
--   Theorem 5.11 program library (C2)
-- statement:
--   Library chunk of the verified oracle-RAM implementation of the Theorem 5.11 mechanism (Multidimensional Budget-Feasible Mechanism Design, Sections 5 and 8). It contains the modified XOS-Gen mechanism with an approximate $V_1$ (universal budget feasibility and the value bound), the $(2+\varepsilon)$-approximation of $V^*(A)$ for superadditive costs and monotone XOS valuations (enumeration of small sets plus a constrained-demand sweep), the high-level program realizing the mixture, and the correctness, work bounds and output law of each program stage. It builds on the Theorem 4.7 library `MBFM47_C7` and is consumed by the proof of `MultidimBFM.theorem_5_11_v3_poly`.
--
--   **Formalization Note** This file is a proof library (definitions together with supporting lemmas), split into chunks only to stay within the compile limit.
-- source:
--   Neogi–Pashkovich–Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Theorem 5.11 and Section 8.1 (polynomial-time implementation)

import Definitions.hex_22.hex_ed.Def_MBFM511_C1


namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

abbrev qQ : ℕ := 13
abbrev qTOT : ℕ := 14
abbrev qC : ℕ := 15
abbrev qX : ℕ := 16
abbrev qDG : ℕ := 17
abbrev qD : ℕ := 18
abbrev qL : ℕ := 19
abbrev qW : ℕ := 20
abbrev qI : ℕ := 21
abbrev qKAP : ℕ := 22
abbrev qVAL : ℕ := 23
abbrev qNP1 : ℕ := 24
abbrev qR : ℕ := 25
abbrev qJ : ℕ := 26
abbrev qT3 : ℕ := 27
abbrev qT4 : ℕ := 28
abbrev qT5 : ℕ := 29
abbrev qT6 : ℕ := 30
abbrev qT7 : ℕ := 31

abbrev bW1 : ℕ := 3
abbrev bU : ℕ := 4
abbrev bDD : ℕ := 5
abbrev bSS : ℕ := 6
abbrev bT : ℕ := 7
abbrev bX1 : ℕ := 8
abbrev bX2 : ℕ := 9
abbrev bW2 : ℕ := 10
abbrev bPA : ℕ := 11
abbrev bSV : ℕ := 15

def cdq : St := seqs [
  .const rT1 3, .qst rZERO rT1, .qst rONE qKAP, .const rT2 2, .qst rT2 qVAL,
  forUp rE rN (seqs [.ld rT1 bU rE, .const rT2 3, .add rT2 rT2 rE, .qst rT2 rT1]),
  .const rT2 3, .add rT2 rT2 rN, .query rT2,
  forUp rE rN (seqs [.add rT2 rE rONE, .rld rT1 rT2, .st bDD rE rT1])]

def upd (o : ℕ) : St := seqs [
  evalC o,
  .ite rB rCD .skip (seqs [evalV o, .ite qQ rVD (.add qQ rVD rZERO) .skip])]

def knapSt (R Dd : ℕ) : St := seqs [
  .const qQ 0,
  .add qNP1 rN rONE, .const qTOT 1, .const qR (R : ℚ), .const qDG 0,
  .loop qDG qR (seqs [.mul qTOT qTOT qNP1, .add qDG qDG rONE]),
  .const qC 0,
  .loop qC qTOT (seqs [
     zeroArr bSS,
     .add qX qC rZERO, .const qDG 0,
     .loop qDG qR (seqs [
        .div rT1 qX qNP1, .floor rT2 rT1,
        .mul rT1 rT2 qNP1, .sub qD qX rT1,
        .add qX rT2 rZERO,
        .ite qD rN (seqs [.ld rT1 bU qD, .st bSS qD rT1]) .skip,
        .add qDG qDG rONE]),
     upd bSS,
     .add qC qC rONE]),
  .const qL 0,
  .const qI 0,
  .loop qI rN (seqs [
     .ld rT1 bU qI,
     ifEq rT1 rONE (seqs [zeroArr bSS, .st bSS qI rONE, evalC bSS,
        .ite rB rCD .skip (seqs [evalV bSS, .ite qL rVD (.add qL rVD rZERO) .skip])]) .skip,
     .add qI qI rONE]),
  .ite rZERO qL (seqs [
     .const rT1 3, .div qW qL rT1,
     .const qI 0, .const qTOT ((3 * Dd : ℕ) : ℚ), .mul qTOT qTOT rN,
     .loop qI qTOT (seqs [
        .const rT1 (2 / (Dd : ℚ)), .mul rT1 rT1 qW, .div qKAP rT1 rB,
        .add qVAL qW rZERO,
        cdq,
        upd bDD,
        .const rT1 (1 + 1 / (Dd : ℚ)), .mul qW qW rT1,
        .add qI qI rONE])]) .skip]

def partA (R Dd : ℕ) : St := seqs [
  forUp rE rN (seqs [.ld rT1 bW1 rE, .sub rT1 rONE rT1, .st bU rE rT1]),
  knapSt R Dd,
  .const rT1 0, .st bSV rT1 qQ,
  .ite rZERO qQ
    (seqs [
      .add rT1 rB rB, .div qKAP qQ rT1, .const rT1 2, .div qVAL qQ rT1,
      forUp rE rN (seqs [.ld rT1 bW1 rE, .st bU rE rT1]),
      cdq, copyArr bDD bX1,
      evalV bX1, evalC bX1, .mul rT1 qKAP rCD, .sub qT5 rVD rT1,
      .const qI 0,
      .loop qI rN (seqs [
        .ld rT1 aLD qI,
        ifEq rT1 qI (seqs [
          .ld qT3 aOWN qI,
          forUp rE rN (seqs [.ld rT1 bX1 rE, .ld rT2 aOWN rE, ifEq rT2 qT3 .skip (.const rT1 0),
            .st bT rE rT1]),
          evalC bT, .add qT4 rCD rZERO,
          forUp rE rN (seqs [.ld rT1 bW1 rE, .ld rT2 aOWN rE, ifEq rT2 qT3 (.const rT1 0) .skip,
            .st bU rE rT1]),
          cdq, evalV bDD, evalC bDD, .mul rT1 qKAP rCD, .sub rT1 rVD rT1,
          .sub rT1 qT5 rT1, .div rT1 rT1 qKAP, .add rT1 rT1 qT4, .st bPA qI rT1])
          (.st bPA qI rZERO),
        .add qI qI rONE])])
    (seqs [zeroArr bX1, zeroArr bPA])]

def setG : St :=
  forUp rE rN (seqs [.ld rT2 aOWN rE, .const rT1 0, ifEq rT2 qT3 (.const rT1 1) .skip, .st bU rE rT1])

def m1St : St := seqs [
  setG,
  .add rT1 rB rB, .div qKAP qT5 rT1, .const rT1 2, .div qVAL qT5 rT1,
  cdq, evalV bDD, evalC bDD, .mul rT1 qKAP rCD, .sub rT1 rVD rT1,
  .const rT2 8, .div rT2 qT5 rT2,
  .ite rT1 rT2 .skip (seqs [
    .add rT1 rB rB, .div rT1 rT1 qT5, .mul qT4 rT1 rVD, .const rT2 4, .div rT2 rB rT2,
    .sub qT4 qT4 rT2,
    .const qT6 1, .add qT7 qT3 rZERO, copyArr bDD bX2,
    .const rT2 2, .st bSV rT2 qT4])]

def m2St : St := seqs [
  .const qT4 0, .const qX 0, .const qD 0,
  .const qC 0,
  .loop qC rN (seqs [
    .ld rT1 aOWN qC,
    ifEq rT1 qT3 (seqs [
      zeroArr bSS, .st bSS qC rONE, evalV bSS,
      .const rT2 8, .div rT2 qT5 rT2,
      .ite rVD rT2 .skip (seqs [
        evalC bSS,
        .ite rCD qX (seqs [.add qX rCD rZERO, .add qD qC rZERO, .const qT4 1])
          (ifEq qT4 rZERO (seqs [.add qX rCD rZERO, .add qD qC rZERO, .const qT4 1]) .skip)])]) .skip,
    .add qC qC rONE]),
  ifEq qT4 rONE (.ite rB qX .skip (seqs [
    .const qT6 1, .add qT7 qT3 rZERO, zeroArr bX2, .st bX2 qD rONE,
    .const rT2 2, .st bSV rT2 rB])) .skip]

def partB (R Dd : ℕ) : St := seqs [
  .const qT5 0,
  .const qJ 0,
  .loop qJ rN (seqs [
    .ld rT1 aLD qJ,
    ifEq rT1 qJ (seqs [
      .ld rT1 bW2 qJ,
      ifEq rT1 rZERO (seqs [.ld qT3 aOWN qJ, setG, knapSt R Dd,
        .ite qT5 qQ (.add qT5 qQ rZERO) .skip]) .skip]) .skip,
    .add qJ qJ rONE]),
  .const qT6 0, .const qT7 0,
  zeroArr bX2,
  .ite rZERO qT5 (seqs [
    .const qJ 0,
    .loop qJ rN (seqs [
      .ld rT1 aLD qJ,
      ifEq rT1 qJ (seqs [
        .ld rT1 bW2 qJ,
        ifEq rT1 rONE (seqs [
          .ld qT3 aOWN qJ,
          .const qT4 1,
          ifEq qT6 rONE (.ite qT3 qT7 .skip (.const qT4 0)) .skip,
          ifEq qT4 rONE (seqs [.const rT1 3, .ld rT2 bSV rT1, ifEq rT2 rZERO m1St m2St]) .skip])
          .skip]) .skip,
      .add qJ qJ rONE])]) .skip,
  .const rT1 4, .st bSV rT1 qT6, .const rT1 5, .st bSV rT1 qT7]

def S2a (R Dd : ℕ) : St := seqs [
  forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st bW1 rE rT2]),
  partA R Dd,
  .const 29 0, .add 30 rN rONE]

def S2b (R Dd : ℕ) (p : ℚ) : St := seqs [
  forUp rE rN (seqs [.ld rT1 aLD rE, .ld rT2 aCN rT1, .st bW2 rE rT2]),
  .ld rT2 aCN rN, .const rT1 3, .st bSV rT1 rT2,
  partB R Dd,
  .const rT1 p, .qst rZERO rT1, .const rT2 (1 - p), .qst rONE rT2, .const 27 2]

def S3 : St := seqs [
  ifEq 31 rZERO
    (seqs [
      forUp rE rN (seqs [.ld rT1 bX1 rE, .ost rE rT1]),
      .const qI 0,
      .loop qI rN (seqs [
        .ld rT1 aLD qI,
        ifEq rT1 qI (seqs [.ld rT1 aOWN qI, .add rT1 rT1 rN, .ld rT2 bPA qI, .ost rT1 rT2]) .skip,
        .add qI qI rONE])])
    (seqs [
      forUp rE rN (seqs [.ld rT1 bX2 rE, .ost rE rT1]),
      .const rT1 4, .ld rT2 bSV rT1,
      ifEq rT2 rONE (seqs [.const rT1 5, .ld rT1 bSV rT1, .add rT1 rN rT1, .const rT2 2, .ld rT2 bSV rT2,
        .ost rT1 rT2]) .skip]),
  .add rT1 rN rK, .olen rT1]

end P511



namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

section Ref
variable {n k : ℕ}

def ansCD (O : Oracle) (κ V : ℚ) (A : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun e : Fin n => (O (3 :: κ :: V :: encSet A)).getD e 0 = 1)

def stepQ (O : Oracle) (owner : Fin n → Fin k) (B q : ℚ) (S : Finset (Fin n)) : ℚ :=
  if costTot O owner S ≤ B then (if q < valQ O S then valQ O S else q) else q

def decodeSet (n R C : ℕ) : Finset (Fin n) :=
  univ.filter (fun e : Fin n => ∃ j < R, C / (n + 1) ^ j % (n + 1) = (e : ℕ))

def enumR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R : ℕ) (A : Finset (Fin n)) : ℚ :=
  (List.range ((n + 1) ^ R)).foldl (fun q C => stepQ O owner B q (decodeSet n R C ∩ A)) 0

def LR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n)) : ℚ :=
  (List.finRange n).foldl (fun l e =>
    if e ∈ A ∧ costTot O owner {e} ≤ B ∧ l < valQ O {e} then valQ O {e} else l) 0

def wR (L : ℚ) (Dd i : ℕ) : ℚ := L / 3 * (1 + 1 / (Dd : ℚ)) ^ i

def knapR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (A : Finset (Fin n)) : ℚ :=
  if 0 < LR O owner B A then
    (List.range (3 * Dd * n)).foldl (fun q i =>
      stepQ O owner B q (ansCD O (2 / (Dd : ℚ) * wR (LR O owner B A) Dd i / B)
        (wR (LR O owner B A) Dd i) A)) (enumR O owner B R A)
  else enumR O owner B R A

def KA (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) : ℚ :=
  knapR O owner B R Dd (U1 owner ω)

def selA (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) : Finset (Fin n) :=
  ansCD O (KA O owner B R Dd ω / (B + B)) (KA O owner B R Dd ω / 2) (U2 owner ω)

def objQ (O : Oracle) (owner : Fin n → Fin k) (κ : ℚ) (S : Finset (Fin n)) : ℚ :=
  valQ O S - κ * costTot O owner S

def payA (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) (i : Fin k) : ℚ :=
  costTot O owner (selA O owner B R Dd ω ∩ G owner i) +
    (objQ O owner (KA O owner B R Dd ω / (B + B)) (selA O owner B R Dd ω) -
      objQ O owner (KA O owner B R Dd ω / (B + B))
        (ansCD O (KA O owner B R Dd ω / (B + B)) (KA O owner B R Dd ω / 2)
          (U2 owner ω \ G owner i))) / (KA O owner B R Dd ω / (B + B))

def allocA (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) : Finset (Fin n) :=
  if 0 < KA O owner B R Dd ω then selA O owner B R Dd ω else ∅

open Classical in

noncomputable def paysA (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k)
    (i : Fin k) : ℚ :=
  if 0 < KA O owner B R Dd ω ∧ (∃ e, owner e = i) then payA O owner B R Dd ω i else 0

def apxR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (i : Fin k) : ℚ :=
  knapR O owner B R Dd (G owner i)

def ValB (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) : ℚ :=
  (List.finRange n).foldl (fun q e =>
    if leader owner e = e ∧ ω (owner e) = false ∧ q < apxR O owner B R Dd (owner e)
    then apxR O owner B R Dd (owner e) else q) 0

def m1R (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (i : Fin k) (V : ℚ) : Finset (Fin n) :=
  ansCD O (V / (B + B)) (V / 2) (G owner i)

def m2R (O : Oracle) (owner : Fin n → Fin k) (i : Fin k) (V : ℚ) : Option (Fin n × ℚ) :=
  (List.finRange n).foldl (fun st f =>
    if owner f = i ∧ ¬ valQ O {f} < V / 8 then
      (match st with
       | none => some (f, costTot O owner {f})
       | some (g, x) => if costTot O owner {f} < x then some (f, costTot O owner {f}) else some (g, x))
    else st) none

def mjR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (j : Bool) (i : Fin k) (V : ℚ) :
    Bool × Finset (Fin n) × ℚ :=
  if j then
    (match m2R O owner i V with
     | some (g, x) => if B < x then (false, ∅, 0) else (true, {g}, B)
     | none => (false, ∅, 0))
  else
    (if objQ O owner (V / (B + B)) (m1R O owner B i V) < V / 8 then (false, ∅, 0)
     else (true, m1R O owner B i V, (B + B) / V * valQ O (m1R O owner B i V) - B / 4))

def winR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (j : Bool) (ω : Split k) (V : ℚ) :
    Option (Fin k × Finset (Fin n) × ℚ) :=
  (List.finRange n).foldl (fun st e =>
    if leader owner e = e ∧ ω (owner e) = true ∧
        st.elim true (fun x => decide (owner e < x.1)) = true then
      (if (mjR O owner B j (owner e) V).1 then
        some (owner e, (mjR O owner B j (owner e) V).2.1, (mjR O owner B j (owner e) V).2.2)
       else st)
    else st) none

def outBR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) (j : Bool) :
    Option (Fin k × Finset (Fin n) × ℚ) :=
  if 0 < ValB O owner B R Dd ω then winR O owner B j ω (ValB O owner B R Dd ω) else none

def allocB (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) (j : Bool) :
    Finset (Fin n) :=
  match outBR O owner B R Dd ω j with
  | some (_, S, _) => S
  | none => ∅

def paysB (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (ω : Split k) (j : Bool)
    (i : Fin k) : ℚ :=
  match outBR O owner B R Dd ω j with
  | some (w, _, q) => if w = i then q else 0
  | none => 0

noncomputable def outR (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (ω ω' : Split k) (j : Bool) (t : ℤ) : List ℚ :=
  if t = 0 then encSet (allocA O owner B R Dd ω) ++ List.ofFn (paysA O owner B R Dd ω)
  else encSet (allocB O owner B R Dd ω' j) ++ List.ofFn (paysB O owner B R Dd ω' j)

end Ref

end P511


set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

def CDok (n : ℕ) (O : Oracle) : Prop :=
  ∀ (κ V : ℚ) (A : Finset (Fin n)), 0 ≤ κ → 0 ≤ V →
    ∃ D, D ⊆ A ∧ O (3 :: κ :: V :: encSet A) = encSet D

def knapRegs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def SplitArr {n k : ℕ} (h : HS) (o : ℕ) (owner : Fin n → Fin k) (ω : Split k) : Prop :=
  ∀ e : Fin n, h.ar o e = if ω (owner e) then 1 else 0

def LeadArr {n k : ℕ} (h : HS) (owner : Fin n → Fin k) : Prop :=
  ∀ e : Fin n, h.ar aLD e = ((leader owner e : ℕ) : ℚ)

def brRegs : List ℕ :=
  [rE, rF, rT1, rT2, rCD, rPI, rFL, rVD, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31]

def coinB {n : ℕ} (r2 : Fin (n + 1) → Bool) : Fin n → Bool := fun e => r2 e.castSucc
def coinJ {n : ℕ} (r2 : Fin (n + 1) → Bool) : Bool := r2 (Fin.last n)

def S2aPost (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (r1 : Fin n → Bool) (h : HS) : Prop :=
  Ctx L n h ∧ h.sc rK = (k : ℚ) ∧ h.sc rB = B ∧ OwnArr h owner ∧ LeadArr h owner ∧
  SetArr h bX1 (allocA O owner B R Dd (splitOf owner r1)) ∧
  (∀ e : Fin n, leader owner e = e →
    h.ar bPA e = paysA O owner B R Dd (splitOf owner r1) (owner e)) ∧
  h.sc 29 = 0 ∧ h.sc 30 = ((n + 1 : ℕ) : ℚ) ∧
  h.out = (fun _ => 0) ∧ h.olen = 0

def S2Post (L : Lay) (O : Oracle) {n k : ℕ} (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ) (p : ℚ)
    (r1 : Fin n → Bool) (r2 : Fin (n + 1) → Bool) (h : HS) : Prop :=
  Ctx L n h ∧ h.sc rK = (k : ℚ) ∧ h.sc rB = B ∧ OwnArr h owner ∧ LeadArr h owner ∧
  SetArr h bX1 (allocA O owner B R Dd (splitOf owner r1)) ∧
  (∀ e : Fin n, leader owner e = e →
    h.ar bPA e = paysA O owner B R Dd (splitOf owner r1) (owner e)) ∧
  SetArr h bX2 (allocB O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2)) ∧
  h.ar bSV 4 =
    (if outBR O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2) = none then 0 else 1) ∧
  (∀ w S q, outBR O owner B R Dd (splitOf owner (coinB r2)) (coinJ r2) = some (w, S, q) →
    h.ar bSV 5 = ((w : ℕ) : ℚ) ∧ h.ar bSV 2 = q) ∧
  h.sc 27 = 2 ∧ h.qb 0 = p ∧ h.qb 1 = 1 - p ∧
  h.out = (fun _ => 0) ∧ h.olen = 0

end P511


set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47 T511Aux

section Defs
variable {n k : ℕ}

def GoodC (C : Fin k → Set (CostFn n)) (v : Finset (Fin n) → ℝ) (c : Profile n k) : Prop :=
  InClass C c ∧ ∃ σ, IsRatInstance σ v c

open Classical in

noncomputable def knapF (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (D : ℕ) (orc : Profile n k → Oracle) :
    Split k → Profile n k → ℝ := fun ω c =>
  if h : ∃ c', GoodC C v c' ∧ ∀ i, ω i = false → c' i = c i then
    ((KA (orc h.choose) owner B D D ω : ℚ) : ℝ)
  else xosGenV1 owner v B (fun j => if ω j = false then c j else fun _ => 0) ω

open Classical in
noncomputable def selF (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (D : ℕ) (orc : Profile n k → Oracle) :
    Split k → Profile n k → Finset (Fin n) := fun ω c =>
  if GoodC C v c then selA (orc c) owner B D D ω
  else if h : ∃ S, IsCDemandMax owner v c (U2 owner ω)
      (1 / 2 * knapF owner C v B D orc ω c / B) (1 / 2 * knapF owner C v B D orc ω c) S
    then h.choose else ∅

open Classical in
noncomputable def apxF (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (D : ℕ) (orc : Profile n k → Oracle) :
    Fin k → CostFn n → ℝ := fun i ci =>
  if h : ∃ c', GoodC C v c' ∧ c' i = ci then ((apxR (orc h.choose) owner B D D i : ℚ) : ℝ)
  else optOf owner v B i ci

open Classical in
noncomputable def m1F (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (orc : Profile n k → Oracle) :
    Fin k → ℝ → CostFn n → Finset (Fin n) := fun i Val ci =>
  if h : ∃ x : ℚ × Profile n k, ((x.1 : ℚ) : ℝ) = Val ∧ GoodC C v x.2 ∧ x.2 i = ci then
    m1R (orc h.choose.2) owner B i h.choose.1
  else if h' : ∃ S, S ⊆ G owner i ∧ v S ≤ Val / 2 ∧ ∀ T, T ⊆ G owner i → v T ≤ Val / 2 →
      v T - Val / (2 * B) * ci T ≤ v S - Val / (2 * B) * ci S then h'.choose else ∅

noncomputable def m2Fo (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) :
    Fin k → ℝ → CostFn n → Option (Fin n) := fun i Val ci =>
  (List.finRange n).foldl (fun st f =>
    if owner f = i ∧ ¬ v {f} < Val / 8 then
      (match st with
       | none => some f
       | some g => if ci {f} < ci {g} then some f else some g)
    else st) none

noncomputable def m2F (hn : 0 < n) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) :
    Fin k → ℝ → CostFn n → Fin n := fun i Val ci => (m2Fo owner v i Val ci).getD ⟨0, hn⟩

noncomputable def mix511 (hn : 0 < n) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℚ) (D : ℕ) (orc : Profile n k → Oracle) (p : ℝ) :
    FinMixMech n k (Split k × Bool × (Split k × Bool)) :=
  FinMixMech.ofRules (xosGenCDemdProb p)
    (xosGenApxAlloc owner v (B : ℝ) (knapF owner C v B D orc) (selF owner C v B D orc)
      (apxF owner C v B D orc) (m1F owner C v B orc) (m2F hn owner v))
    (payK owner v (B : ℝ) (knapF owner C v B D orc) (selF owner C v B D orc)
      (apxF owner C v B D orc) (m1F owner C v B orc) (m2F hn owner v))

noncomputable def lawL (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (D : ℕ) (p : ℚ)
    (l : List ℚ) : ℝ :=
  ∑ r1 : Fin n → Bool, (1 / 2 ^ n : ℝ) * ∑ r2 : Fin (n + 1) → Bool, (1 / 2 ^ (n + 1) : ℝ) *
    ((p : ℝ) * (if outR O owner B D D (splitOf owner r1) (splitOf owner (coinB r2)) (coinJ r2) 0 = l
        then 1 else 0) +
     (1 - (p : ℝ)) * (if outR O owner B D D (splitOf owner r1) (splitOf owner (coinB r2))
        (coinJ r2) 1 = l then 1 else 0))

end Defs

variable {n k : ℕ}

end P511


set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

variable {n k : ℕ}

theorem KCR_encSet_getD (S : Finset (Fin n)) (e : Fin n) :
    (encSet S).getD (e : ℕ) 0 = if e ∈ S then 1 else 0 := by
  unfold encSet
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem KCR_decode_enc (S : Finset (Fin n)) :
    univ.filter (fun e : Fin n => (encSet S).getD (e : ℕ) 0 = 1) = S := by
  ext e
  simp only [mem_filter, mem_univ, true_and, KCR_encSet_getD]
  split_ifs with h <;> simp [h]

theorem KCR_valQ (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) : ((valQ O S : ℚ) : ℝ) = v S := by
  obtain ⟨r, h1, h2⟩ := hO.2.1 S
  unfold valQ; rw [h1]; simpa using h2

theorem KCR_costTot (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) :
    ((costTot O owner S : ℚ) : ℝ) = totalCost owner c S := by
  unfold costTot totalCost
  push_cast
  have h1 : ∀ i ∈ S.image owner, ((costQ O (i : ℕ) (S ∩ G owner i) : ℚ) : ℝ) = c i (S ∩ G owner i) := by
    intro i _
    obtain ⟨r, h1, h2⟩ := hO.2.2 i (S ∩ G owner i)
    unfold costQ; rw [h1]; simpa using h2
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  have : S ∩ G owner i = ∅ := by
    ext e
    simp only [mem_inter, G, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro he hown
    exact hi (Finset.mem_image.mpr ⟨e, he, hown⟩)
  rw [this]; exact (hc i).2.1

theorem KCR_ansCD (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (O : Oracle) (hO : IsCDemandOracle owner v c O) (κ V : ℚ)
    (A : Finset (Fin n)) (hκ : 0 ≤ κ) (hV : 0 ≤ V) :
    IsCDemandMax owner v c A (κ : ℝ) (V : ℝ) (ansCD O κ V A) := by
  obtain ⟨D, hD1, hD2⟩ := hO.2 κ V A hκ ⟨∅, Finset.empty_subset _, by
    rw [hv.1]; exact_mod_cast hV⟩
  unfold ansCD; rw [hD1, KCR_decode_enc]; exact hD2

theorem ok511 (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (O : Oracle) (hO : IsCDemandOracle owner v c O) (σ : ℕ)
    (hrat : IsRatInstance σ v c) : OK O owner σ ∧ CDok n O := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p A hp
    obtain ⟨D, h1, h2, -⟩ := hO.1.1 p A hp
    exact ⟨D, h2, h1⟩
  · intro S
    obtain ⟨r, h1, h2⟩ := hO.1.2.1 S
    obtain ⟨q, hq1, hq2⟩ := hrat.1 S
    have : r = q := by exact_mod_cast h2.trans hq1.symm
    exact ⟨r, h1, this ▸ hq2⟩
  · intro i S
    obtain ⟨r, h1, h2⟩ := hO.1.2.2 i S
    obtain ⟨q, hq1, hq2⟩ := hrat.2 i S
    have : r = q := by exact_mod_cast h2.trans hq1.symm
    exact ⟨r, h1, this ▸ hq2⟩
  · intro κ V A hκ hV
    obtain ⟨D, hD1, hD2⟩ := hO.2 κ V A hκ ⟨∅, Finset.empty_subset _, by
      rw [hv.1]; exact_mod_cast hV⟩
    exact ⟨D, hD2.1, hD1⟩

theorem KCR_fold_ge {α : Type*} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ)
    (S : α → Finset (Fin n)) (l : List α) (q0 : ℚ) :
    q0 ≤ l.foldl (fun q x => stepQ O owner B q (S x)) q0 ∧
      ∀ x ∈ l, costTot O owner (S x) ≤ B →
        valQ O (S x) ≤ l.foldl (fun q x => stepQ O owner B q (S x)) q0 := by
  induction l generalizing q0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨ih1, ih2⟩ := ih (stepQ O owner B q0 (S a))
    have hs : q0 ≤ stepQ O owner B q0 (S a) := by
      unfold stepQ; split_ifs with h1 h2 <;> first | exact le_refl _ | exact le_of_lt h2
    refine ⟨hs.trans ih1, ?_⟩
    rintro x (rfl | hx) hxc
    · have : valQ O (S x) ≤ stepQ O owner B q0 (S x) := by
        unfold stepQ; rw [if_pos hxc]; split_ifs with h2
        · exact le_refl _
        · exact not_lt.mp h2
      exact this.trans ih1
    · exact ih2 x hx hxc

theorem KCR_fold_le {α : Type*} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ)
    (S : α → Finset (Fin n)) (l : List α) (q0 : ℚ) (M : ℝ) (h0 : (q0 : ℝ) ≤ M)
    (h : ∀ x ∈ l, costTot O owner (S x) ≤ B → (valQ O (S x) : ℝ) ≤ M) :
    ((l.foldl (fun q x => stepQ O owner B q (S x)) q0 : ℚ) : ℝ) ≤ M := by
  induction l generalizing q0 with
  | nil => simpa using h0
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold stepQ; split_ifs with h1 h2
    · exact h a (List.mem_cons_self) h1
    · exact h0
    · exact h0

theorem KCR_LR_fold_ge (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n))
    (l : List (Fin n)) (q0 : ℚ) :
    q0 ≤ l.foldl (fun l e =>
      if e ∈ A ∧ costTot O owner {e} ≤ B ∧ l < valQ O {e} then valQ O {e} else l) q0 ∧
    ∀ e ∈ l, e ∈ A → costTot O owner {e} ≤ B → valQ O {e} ≤ l.foldl (fun l e =>
      if e ∈ A ∧ costTot O owner {e} ≤ B ∧ l < valQ O {e} then valQ O {e} else l) q0 := by
  induction l generalizing q0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    set q1 := (if a ∈ A ∧ costTot O owner {a} ≤ B ∧ q0 < valQ O {a} then valQ O {a} else q0)
      with hq1
    obtain ⟨ih1, ih2⟩ := ih q1
    have hs : q0 ≤ q1 := by
      rw [hq1]; split_ifs with h1
      · exact le_of_lt h1.2.2
      · exact le_refl _
    refine ⟨hs.trans ih1, ?_⟩
    rintro x (rfl | hx) hxA hxc
    · have : valQ O {x} ≤ q1 := by
        rw [hq1]; split_ifs with h1
        · exact le_refl _
        · push Not at h1; exact h1 hxA hxc
      exact this.trans ih1
    · exact ih2 x hx hxA hxc

theorem KCR_LR_fold_le (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (A : Finset (Fin n))
    (l : List (Fin n)) (q0 : ℚ) (M : ℝ) (h0 : (q0 : ℝ) ≤ M)
    (h : ∀ e ∈ l, e ∈ A → costTot O owner {e} ≤ B → (valQ O {e} : ℝ) ≤ M) :
    ((l.foldl (fun l e =>
      if e ∈ A ∧ costTot O owner {e} ≤ B ∧ l < valQ O {e} then valQ O {e} else l) q0 : ℚ) : ℝ)
      ≤ M := by
  induction l generalizing q0 with
  | nil => simpa using h0
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    split_ifs with h1
    · exact h a (List.mem_cons_self) h1.1 h1.2.1
    · exact h0

theorem KCR_decode_exists (R : ℕ) :
    ∀ Z : Finset (Fin n), Z.card ≤ R → ∃ C < (n + 1) ^ R, decodeSet n R C = Z := by
  classical
  induction R with
  | zero =>
    intro Z hZ
    refine ⟨0, by simp, ?_⟩
    have : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    ext e; simp [decodeSet]
  | succ R ih =>
    intro Z hZ

    obtain ⟨d, hd, Z', hZ'c, hZ'⟩ : ∃ d : ℕ, d < n + 1 ∧ ∃ Z' : Finset (Fin n), Z'.card ≤ R ∧
        Z = Z' ∪ univ.filter (fun e : Fin n => (e : ℕ) = d) := by
      by_cases hZe : Z.Nonempty
      · obtain ⟨e, he⟩ := hZe
        refine ⟨e, by omega, Z.erase e, ?_, ?_⟩
        · have := Finset.card_erase_of_mem he; omega
        · ext x
          simp only [mem_union, mem_erase, mem_filter, mem_univ, true_and]
          constructor
          · intro hx; by_cases hxe : x = e
            · right; rw [hxe]
            · left; exact ⟨hxe, hx⟩
          · rintro (⟨-, hx⟩ | hx)
            · exact hx
            · rw [Fin.ext hx]; exact he
      · refine ⟨n, by omega, ∅, by simp, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hZe
        ext x; simp [hZe]; omega
    obtain ⟨C', hC', hdec⟩ := ih Z' hZ'c
    refine ⟨d + (n + 1) * C', ?_, ?_⟩
    · have h1 : (n + 1) * (C' + 1) ≤ (n + 1) * (n + 1) ^ R := Nat.mul_le_mul_left _ hC'
      rw [pow_succ']; nlinarith
    · have hdiv0 : (d + (n + 1) * C') % (n + 1) = d := by
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hd
      have hdivj : ∀ j, (d + (n + 1) * C') / (n + 1) ^ (j + 1) = C' / (n + 1) ^ j := by
        intro j
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hd, zero_add]
      rw [hZ', ← hdec]
      ext e
      simp only [decodeSet, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨j, hj, hje⟩
        cases j with
        | zero => right; simpa [hdiv0] using hje.symm
        | succ j => left; exact ⟨j, by omega, by rw [hdivj] at hje; exact hje⟩
      · rintro (⟨j, hj, hje⟩ | he)
        · exact ⟨j + 1, by omega, by rw [hdivj]; exact hje⟩
        · exact ⟨0, by omega, by simpa [hdiv0] using he.symm⟩

theorem KCR_knap_ge_enum (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (A : Finset (Fin n)) : enumR O owner B R A ≤ knapR O owner B R Dd A := by
  unfold knapR; split_ifs
  · exact (KCR_fold_ge O owner B _ _ _).1
  · exact le_refl _

theorem KCR_knap_ge_sweep (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (A : Finset (Fin n)) (hL : 0 < LR O owner B A) (i : ℕ) (hi : i < 3 * Dd * n)
    (hc : costTot O owner (ansCD O (2 / (Dd : ℚ) * wR (LR O owner B A) Dd i / B)
        (wR (LR O owner B A) Dd i) A) ≤ B) :
    valQ O (ansCD O (2 / (Dd : ℚ) * wR (LR O owner B A) Dd i / B)
        (wR (LR O owner B A) Dd i) A) ≤ knapR O owner B R Dd A := by
  unfold knapR; rw [if_pos hL]
  exact (KCR_fold_ge O owner B (fun i => ansCD O (2 / (Dd : ℚ) * wR (LR O owner B A) Dd i / B)
        (wR (LR O owner B A) Dd i) A) _ _).2 i (List.mem_range.mpr hi) hc

theorem KCR_knap_le (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (A : Finset (Fin n)) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ S ⊆ A, costTot O owner S ≤ B → (valQ O S : ℝ) ≤ M)
    (hans : ∀ κ V : ℚ, 0 ≤ κ → 0 ≤ V → ansCD O κ V A ⊆ A) (hB : 0 < B) :
    ((knapR O owner B R Dd A : ℚ) : ℝ) ≤ M := by
  have hE : ((enumR O owner B R A : ℚ) : ℝ) ≤ M := by
    unfold enumR
    exact KCR_fold_le O owner B _ _ _ M (by simpa using hM)
      (fun C _ hC => h _ Finset.inter_subset_right hC)
  unfold knapR; split_ifs with hL
  · have hw : ∀ i, 0 ≤ wR (LR O owner B A) Dd i := fun i => by
      unfold wR
      exact mul_nonneg (div_nonneg hL.le (by norm_num)) (pow_nonneg (by positivity) _)
    exact KCR_fold_le O owner B _ _ _ M hE (fun i _ hC => h _ (hans _ _
      (div_nonneg (mul_nonneg (by positivity) (hw i)) hB.le) (hw i)) hC)
  · exact hE

theorem KCR_enum_nonneg (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R : ℕ)
    (A : Finset (Fin n)) : 0 ≤ enumR O owner B R A := (KCR_fold_ge O owner B _ _ _).1

theorem KCR_arith (D OPT x K : ℝ) (hD : 6 ≤ D) (hOPT : 0 ≤ OPT)
    (h1 : (1 / 2 - 1 / D) * OPT ≤ x) (h2 : (1 - 1 / D * (1 + 1 / D)) * x ≤ K) :
    (D - 4) * OPT ≤ 2 * D * K := by
  set δ := 1 / D with hδ
  have hDδ : D * δ = 1 := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ6 : δ ≤ 1 / 6 := by rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) hD
  have hc : 0 ≤ 1 - δ * (1 + δ) := by nlinarith
  have h3 : (1 - δ * (1 + δ)) * ((1 / 2 - δ) * OPT) ≤ K :=
    le_trans (mul_le_mul_of_nonneg_left h1 hc) h2
  have h4 : (1 / 2 - 2 * δ) * OPT ≤ (1 - δ * (1 + δ)) * ((1 / 2 - δ) * OPT) := by
    have h0 : 0 ≤ (δ / 2 + δ ^ 2 / 2 + δ ^ 3) * OPT :=
      mul_nonneg (by positivity) hOPT
    have e : (1 - δ * (1 + δ)) * ((1 / 2 - δ) * OPT) - (1 / 2 - 2 * δ) * OPT =
      (δ / 2 + δ ^ 2 / 2 + δ ^ 3) * OPT := by ring
    linarith
  have h5 : (D - 4) * OPT = 2 * D * ((1 / 2 - 2 * δ) * OPT) := by
    have : 2 * D * ((1 / 2 - 2 * δ) * OPT) = (D - 4 * (D * δ)) * OPT := by ring
    rw [this, hDδ]; ring
  rw [h5]
  have hD0 : 0 ≤ 2 * D := by linarith
  exact mul_le_mul_of_nonneg_left (h4.trans h3) hD0

set_option maxHeartbeats 1000000 in
theorem knapR_correct (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (hxos : CompDesignBFM.IsXOS v) (hmono : IsMonotone v) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (hsup : ∀ i, IsSuperadditive (c i)) (O : Oracle)
    (hO : IsCDemandOracle owner v c O) (B : ℚ) (hB : 0 < B) (A : Finset (Fin n)) (D : ℕ)
    (hD : 6 ≤ D) :
    0 ≤ knapR O owner B D D A ∧ ((knapR O owner B D D A : ℚ) : ℝ) ≤ vStar owner v B c A ∧
      ((D : ℝ) - 4) * vStar owner v B c A ≤ 2 * D * ((knapR O owner B D D A : ℚ) : ℝ) := by
  classical
  have hval := KCR_valQ owner v c O hO.1
  have hcost := KCR_costTot owner v c hc O hO.1
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hDr : (6 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have feas : ∀ S ⊆ A, totalCost owner c S ≤ (B : ℝ) → v S ≤ vStar owner v B c A := by
    intro S hS hSc
    unfold vStar
    exact T511Aux.le_fmax (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hSc⟩)
  have feasQ : ∀ S ⊆ A, costTot O owner S ≤ B → (valQ O S : ℝ) ≤ vStar owner v B c A := by
    intro S hS hSc
    rw [hval]
    refine feas S hS ?_
    rw [← hcost]; exact_mod_cast hSc
  have hOPT0 : 0 ≤ vStar owner v B c A := by
    have := feas ∅ (Finset.empty_subset _) (by
      rw [← hcost]
      have : costTot O owner (∅ : Finset (Fin n)) = 0 := by simp [costTot]
      rw [this]; push_cast; exact hBr.le)
    rwa [hv.1] at this
  have hans : ∀ κ V : ℚ, 0 ≤ κ → 0 ≤ V → ansCD O κ V A ⊆ A := fun κ V hκ hV =>
    (KCR_ansCD owner v hv c O hO κ V A hκ hV).1
  have hup := KCR_knap_le O owner B D D A _ hOPT0 feasQ hans hB
  have hknap0 : 0 ≤ knapR O owner B D D A :=
    (KCR_enum_nonneg O owner B D A).trans (KCR_knap_ge_enum O owner B D D A)
  refine ⟨hknap0, hup, ?_⟩

  set OPT := vStar owner v B c A with hOPT
  have hL0 : 0 ≤ LR O owner B A := (KCR_LR_fold_ge O owner B A _ _).1
  have hLge : ∀ e ∈ A, costTot O owner {e} ≤ B → valQ O {e} ≤ LR O owner B A :=
    fun e he hce => (KCR_LR_fold_ge O owner B A _ _).2 e (List.mem_finRange e) he hce
  have hLle : ((LR O owner B A : ℚ) : ℝ) ≤ OPT := by
    unfold LR
    exact KCR_LR_fold_le O owner B A _ _ _ (by simpa using hOPT0)
      (fun e _ he hce => feasQ {e} (Finset.singleton_subset_iff.mpr he) hce)
  obtain ⟨Z, hZA, hZc, hZv, hZor⟩ := T511K.cheap_half_split owner c hc hsup v hv hxos hmono
    (B : ℝ) hBr.le A (1 / (D : ℝ)) (by positivity)
  have hZcQ : costTot O owner Z ≤ B := by
    have : ((costTot O owner Z : ℚ) : ℝ) ≤ (B : ℝ) := by rw [hcost]; exact hZc
    exact_mod_cast this
  have hvZ0 : 0 ≤ v Z := hv.2 Z
  suffices hmain : (1 - 1 / (D : ℝ) * (1 + 1 / (D : ℝ))) * v Z ≤
      ((knapR O owner B D D A : ℚ) : ℝ) from
    KCR_arith (D : ℝ) OPT (v Z) _ hDr hOPT0 hZv hmain
  have hcoef : 1 - 1 / (D : ℝ) * (1 + 1 / (D : ℝ)) ≤ 1 := by
    have : 0 ≤ 1 / (D : ℝ) * (1 + 1 / (D : ℝ)) := by positivity
    linarith
  rcases hZor with hcard | hhalf
  ·
    have hcardD : Z.card ≤ D := by
      have hD0 : (0 : ℝ) < D := by linarith
      have : (Z.card : ℝ) ≤ D := by
        have h := mul_le_mul_of_nonneg_right hcard hD0.le
        rwa [mul_assoc, one_div_mul_cancel hD0.ne', mul_one, one_mul] at h
      exact_mod_cast this
    obtain ⟨C, hC, hdec⟩ := KCR_decode_exists D Z hcardD
    have h1 : valQ O Z ≤ enumR O owner B D A := by
      have := (KCR_fold_ge O owner B (fun C => decodeSet n D C ∩ A)
        (List.range ((n + 1) ^ D)) 0).2 C (List.mem_range.mpr hC) (by
          simp only [hdec, Finset.inter_eq_left.mpr hZA]; exact hZcQ)
      simp only [hdec, Finset.inter_eq_left.mpr hZA] at this
      exact this
    have h2 : valQ O Z ≤ knapR O owner B D D A := h1.trans (KCR_knap_ge_enum O owner B D D A)
    have h3 : v Z ≤ ((knapR O owner B D D A : ℚ) : ℝ) := by
      rw [← hval]; exact_mod_cast h2
    nlinarith
  ·
    rcases eq_or_lt_of_le hvZ0 with hz | hvpos
    · rw [← hz, mul_zero]; exact_mod_cast hknap0
    set L := LR O owner B A with hLdef
    have hZne : Z.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; rw [hv.1] at hvpos; exact lt_irrefl _ hvpos

    have hsub : v Z ≤ ∑ e ∈ Z, v {e} := by
      obtain ⟨I, hI⟩ := hxos
      obtain ⟨a, haI, haZ⟩ := (hI Z).1
      simp only at haZ
      rw [← haZ]
      refine Finset.sum_le_sum fun e _ => ?_
      have := (hI {e}).2 ⟨a, haI, rfl⟩
      simpa using this
    have hsingle : ∀ e ∈ Z, v {e} ≤ (L : ℝ) := by
      intro e he
      have hce : totalCost owner c {e} ≤ (B : ℝ) :=
        (T511Aux.totalCost_mono owner hc (Finset.singleton_subset_iff.mpr he)).trans hZc
      have hceQ : costTot O owner {e} ≤ B := by
        have : ((costTot O owner {e} : ℚ) : ℝ) ≤ (B : ℝ) := by rw [hcost]; exact hce
        exact_mod_cast this
      rw [← hval]; exact_mod_cast hLge e (hZA he) hceQ
    have hsumL : ∑ e ∈ Z, v {e} ≤ Z.card * (L : ℝ) := by
      have := Finset.sum_le_sum hsingle
      simpa using this
    have hLr0 : (0 : ℝ) ≤ L := by exact_mod_cast hL0
    have hcardn : (Z.card : ℝ) ≤ n := by
      have := Finset.card_le_univ Z; simp only [Fintype.card_fin] at this; exact_mod_cast this
    have hZnL : v Z ≤ n * (L : ℝ) := by nlinarith
    have hLpos : (0 : ℝ) < L := by
      by_contra hh; push Not at hh
      have : (Z.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
      linarith
    have hLposQ : 0 < L := by exact_mod_cast hLpos
    have hn1 : 1 ≤ n := by
      obtain ⟨e, -⟩ := hZne; exact Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact e.elim0)
    have hL3 : (L : ℝ) / 3 ≤ v Z := by
      have h1 : (1 : ℝ) / 3 ≤ 1 / 2 - 1 / (D : ℝ) := by
        have : 1 / (D : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hDr
        linarith
      have h2 : (1 : ℝ) / 3 * OPT ≤ (1 / 2 - 1 / (D : ℝ)) * OPT :=
        mul_le_mul_of_nonneg_right h1 hOPT0
      linarith

    set δ : ℝ := 1 / (D : ℝ) with hδ
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδ1 : δ ≤ 1 := by
      rw [hδ]; exact (one_div_le_one_div_of_le (by norm_num) hDr).trans (by norm_num)
    have hwR : ∀ i, ((wR L D i : ℚ) : ℝ) = (L : ℝ) / 3 * (1 + δ) ^ i := by
      intro i; unfold wR; push_cast; rfl
    obtain ⟨m, hm⟩ : ∃ m, 3 * D * n = m + 1 := ⟨3 * D * n - 1, by
      have : 1 ≤ 3 * D * n := by nlinarith
      omega⟩
    have hPm : v Z ≤ ((wR L D m : ℚ) : ℝ) := by
      rw [hwR]
      have hB1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) m
      have hmr : (m : ℝ) + 1 = 3 * D * n := by exact_mod_cast hm.symm
      have hDδ : (D : ℝ) * δ = 1 := by rw [hδ]; field_simp
      have hmδ : (m : ℝ) * δ = 3 * n - δ := by
        have : (m : ℝ) * δ = ((m : ℝ) + 1) * δ - δ := by ring
        rw [this, hmr]
        have : 3 * (D : ℝ) * n * δ = 3 * n * ((D : ℝ) * δ) := by ring
        rw [this, hDδ]; ring
      have : (n : ℝ) * L ≤ L / 3 * (1 + m * δ) := by
        rw [hmδ]; nlinarith
      have h2 : L / 3 * (1 + m * δ) ≤ (L : ℝ) / 3 * (1 + δ) ^ m :=
        mul_le_mul_of_nonneg_left hB1 (by positivity)
      linarith
    have hex : ∃ i, v Z ≤ ((wR L D i : ℚ) : ℝ) := ⟨m, hPm⟩
    set i := Nat.find hex with hi
    have hPi : v Z ≤ ((wR L D i : ℚ) : ℝ) := Nat.find_spec hex
    have him : i ≤ m := Nat.find_min' hex hPm
    have hi3 : i < 3 * D * n := by omega
    have hwi : ((wR L D i : ℚ) : ℝ) ≤ (1 + δ) * v Z := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · rw [h0, hwR, pow_zero, mul_one]
        have : 0 ≤ δ * v Z := by positivity
        nlinarith
      · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hlt : j < i := by omega
        have hnot := Nat.find_min hex hlt
        push Not at hnot
        rw [hwR] at hnot ⊢
        rw [hj, pow_succ]
        have : (L : ℝ) / 3 * ((1 + δ) ^ j * (1 + δ)) =
          (L : ℝ) / 3 * (1 + δ) ^ j * (1 + δ) := by ring
        rw [this, mul_comm (1 + δ)]
        exact mul_le_mul_of_nonneg_right hnot.le (by positivity)

    have hw0 : 0 ≤ wR L D i := by
      unfold wR
      exact mul_nonneg (div_nonneg hL0 (by norm_num)) (pow_nonneg (by positivity) _)
    have hκ0 : 0 ≤ 2 / (D : ℚ) * wR L D i / B :=
      div_nonneg (mul_nonneg (by positivity) hw0) hB.le
    have hS := KCR_ansCD owner v hv c O hO _ _ A hκ0 hw0
    have hκcast : (((2 / (D : ℚ) * wR L D i / B : ℚ)) : ℝ) =
        2 * δ * ((wR L D i : ℚ) : ℝ) / (B : ℝ) := by
      rw [hδ]; push_cast; ring
    rw [hκcast] at hS
    obtain ⟨hSc, hSv⟩ := T511K.cheap_sweep owner c hc v (B : ℝ) δ _ hBr hδ0 hδ1 A _ Z hZA hhalf
      hvpos hPi hwi hS
    have hScQ : costTot O owner (ansCD O (2 / (D : ℚ) * wR L D i / B) (wR L D i) A) ≤ B := by
      have : ((costTot O owner (ansCD O (2 / (D : ℚ) * wR L D i / B) (wR L D i) A) : ℚ) : ℝ)
          ≤ (B : ℝ) := by rw [hcost]; exact hSc
      exact_mod_cast this
    have hk := KCR_knap_ge_sweep O owner B D D A hLposQ i hi3 hScQ
    have hk' : v (ansCD O (2 / (D : ℚ) * wR L D i / B) (wR L D i) A) ≤
        ((knapR O owner B D D A : ℚ) : ℝ) := by
      rw [← hval]; exact_mod_cast hk
    exact hSv.trans hk'

end P511


set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47 T511Aux

section MPR
variable {n k : ℕ}

theorem MPR_decode (D : Finset (Fin n)) :
    univ.filter (fun e : Fin n => (encSet D).getD e 0 = 1) = D := by
  ext e
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  have : (encSet D).getD e 0 = if e ∈ D then 1 else 0 := by
    unfold encSet
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [this]
  split_ifs with h <;> simp [h]

theorem MPR_valQ (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) : ((valQ O S : ℚ) : ℝ) = v S := by
  obtain ⟨r, hr, hrv⟩ := hO.2.1 S
  simp [valQ, hr, hrv]

theorem MPR_costQ (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (i : Fin k) (S : Finset (Fin n)) :
    ((costQ O (i : ℕ) S : ℚ) : ℝ) = c i S := by
  obtain ⟨r, hr, hrv⟩ := hO.2.2 i S
  simp [costQ, hr, hrv]

theorem MPR_costTot (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle)
    (hO : IsInstanceOracle owner v c O) (S : Finset (Fin n)) :
    ((costTot O owner S : ℚ) : ℝ) = totalCost owner c S := by
  unfold costTot totalCost
  push_cast
  simp_rw [MPR_costQ owner v c O hO]
  refine sum_subset (subset_univ _) (fun i _ hi => ?_)
  have : S ∩ G owner i = ∅ := by
    ext e
    simp only [mem_inter, G, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro he hown
    exact hi (mem_image.mpr ⟨e, he, hown⟩)
  rw [this]
  exact (hc i).2.1

theorem MPR_ansCD (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (hv : IsValuation v)
    (c : Profile n k) (O : Oracle) (hO : IsCDemandOracle owner v c O) (κ V : ℚ) (hκ : 0 ≤ κ)
    (hV : 0 ≤ V) (A : Finset (Fin n)) :
    IsCDemandMax owner v c A (κ : ℝ) (V : ℝ) (ansCD O κ V A) := by
  obtain ⟨D, hD, hmax⟩ := hO.2 κ V A hκ ⟨∅, empty_subset _, by rw [hv.1]; exact_mod_cast hV⟩
  have : ansCD O κ V A = D := by
    unfold ansCD
    rw [hD]
    exact MPR_decode D
  rw [this]
  exact hmax

theorem MPR_fmax_nonneg {α : Type*} (F : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ fmax F f := by
  unfold fmax
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact le_trans (hf a) (le_sup' f ha)
  · exact le_refl _

theorem MPR_vStar_congr (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c c' : Profile n k) (A : Finset (Fin n)) (h : SameOn owner c c' A) :
    vStar owner v B c A = vStar owner v B c' A := by
  unfold vStar
  congr 1
  refine filter_congr (fun S hS => ?_)
  rw [h S (mem_powerset.mp hS)]

theorem MPR_sameOn_U1 (owner : Fin n → Fin k) (ω : Split k) (c c' : Profile n k)
    (h1 : ∀ i, ω i = false → c i = c' i) (h0 : ∀ i, ω i = true → c i ∅ = 0)
    (h0' : ∀ i, ω i = true → c' i ∅ = 0) : SameOn owner c c' (U1 owner ω) := by
  intro S hS
  unfold totalCost
  refine sum_congr rfl (fun i _ => ?_)
  cases hi : ω i
  · rw [h1 i hi]
  · have : S ∩ G owner i = ∅ := by
      ext e
      simp only [mem_inter, G, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro he hown
      have := hS he
      simp only [U1, mem_filter, mem_univ, true_and] at this
      rw [hown, hi] at this
      exact Bool.noConfusion this
    rw [this, h0 i hi, h0' i hi]

theorem MPR_totalCost_G (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k) (S : Finset (Fin n)) (hS : S ⊆ G owner i) :
    totalCost owner c S = c i S := by
  unfold totalCost
  rw [sum_eq_single i]
  · rw [inter_eq_left.mpr hS]
  · intro j _ hji
    have : S ∩ G owner j = ∅ := by
      ext e
      simp only [mem_inter, G, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro he hown
      have := hS he
      simp only [G, mem_filter, mem_univ, true_and] at this
      exact hji (hown ▸ this)
    rw [this]
    exact (hc j).2.1
  · intro h
    exact absurd (mem_univ i) h

theorem MPR_stepQ_congr (O O' : Oracle) (owner : Fin n → Fin k) (B q : ℚ) (S : Finset (Fin n))
    (hv : valQ O S = valQ O' S) (hc : costTot O owner S = costTot O' owner S) :
    stepQ O owner B q S = stepQ O' owner B q S := by
  unfold stepQ
  rw [hv, hc]

theorem MPR_knapR_congr (O O' : Oracle) (owner : Fin n → Fin k) (B : ℚ) (hB : 0 < B) (R Dd : ℕ)
    (A : Finset (Fin n)) (hv : ∀ S : Finset (Fin n), valQ O S = valQ O' S)
    (hc : ∀ S, S ⊆ A → costTot O owner S = costTot O' owner S)
    (hcd : ∀ κ V : ℚ, O (3 :: κ :: V :: encSet A) = O' (3 :: κ :: V :: encSet A))
    (hsub : ∀ κ V : ℚ, 0 ≤ κ → 0 ≤ V → ansCD O κ V A ⊆ A) :
    knapR O owner B R Dd A = knapR O' owner B R Dd A := by
  have hL : LR O owner B A = LR O' owner B A := by
    unfold LR
    congr 1
    funext l e
    by_cases he : e ∈ A
    · rw [hv {e}, hc {e} (singleton_subset_iff.mpr he)]
    · simp [he]
  have hE : enumR O owner B R A = enumR O' owner B R A := by
    unfold enumR
    congr 1
    funext q C
    exact MPR_stepQ_congr O O' owner B q _ (hv _) (hc _ inter_subset_right)
  have hans : ∀ κ V : ℚ, ansCD O κ V A = ansCD O' κ V A := by
    intro κ V
    unfold ansCD
    rw [hcd]
  unfold knapR
  rw [← hL, hE]
  split_ifs with hpos
  · congr 1
    funext q i
    have hw : 0 ≤ wR (LR O owner B A) Dd i := by
      unfold wR
      refine mul_nonneg (div_nonneg hpos.le (by norm_num)) (pow_nonneg ?_ _)
      have : (0 : ℚ) ≤ 1 / (Dd : ℚ) := by
        rw [one_div]; exact inv_nonneg.mpr (Nat.cast_nonneg _)
      linarith
    have hκ : 0 ≤ 2 / (Dd : ℚ) * wR (LR O owner B A) Dd i / B :=
      div_nonneg (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) hw) hB.le
    rw [← hans]
    exact MPR_stepQ_congr O O' owner B q _ (hv _) (hc _ (hsub _ _ hκ hw))
  · rfl

theorem MPR_knapR_good (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsCDemandOracleFamily owner C v orc)
    (c c' : Profile n k) (hg : GoodC C v c) (hg' : GoodC C v c') (A : Finset (Fin n))
    (hs : SameOn owner c c' A) (R Dd : ℕ) :
    knapR (orc c) owner B R Dd A = knapR (orc c') owner B R Dd A := by
  have hO := horc.2 c hg.1 hg.2
  have hO' := horc.2 c' hg'.1 hg'.2
  have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hg.1 i)
  have hcf' : ∀ i, IsCostFn owner i (c' i) := fun i => hC i _ (hg'.1 i)
  refine MPR_knapR_congr _ _ owner B hB R Dd A ?_ ?_ ?_ ?_
  · intro S
    have h1 := MPR_valQ owner v c _ hO.1 S
    have h2 := MPR_valQ owner v c' _ hO'.1 S
    exact_mod_cast h1.trans h2.symm
  · intro S hS
    have h1 := MPR_costTot owner v c hcf _ hO.1 S
    have h2 := MPR_costTot owner v c' hcf' _ hO'.1 S
    have := hs S hS
    exact_mod_cast h1.trans (this.trans h2.symm)
  · intro κ V
    exact horc.1.2 c c' κ V A hs
  · intro κ V hκ hV
    exact (MPR_ansCD owner v hv c _ hO κ V hκ hV A).1

open Classical in
theorem MPR_dite_choose {α β : Type _} (p q : α → Prop) (hpq : p = q) (f : α → β) (g g' : β)
    (hg : g = g') :
    (if h : ∃ x, p x then f h.choose else g) = (if h : ∃ x, q x then f h.choose else g') := by
  subst hpq; subst hg
  congr

theorem MPR_knapF_good (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsCDemandOracleFamily owner C v orc) (D : ℕ)
    (ω : Split k) (c : Profile n k) (hg : GoodC C v c) :
    knapF owner C v B D orc ω c = ((KA (orc c) owner B D D ω : ℚ) : ℝ) := by
  have hex : ∃ c', GoodC C v c' ∧ ∀ i, ω i = false → c' i = c i := ⟨c, hg, fun _ _ => rfl⟩
  unfold knapF
  rw [dif_pos hex]
  have hs := hex.choose_spec
  congr 1
  unfold KA
  refine MPR_knapR_good owner C hC v hv B hB orc horc _ _ hs.1 hg _ ?_ D D
  exact MPR_sameOn_U1 owner ω _ _ hs.2 (fun i _ => (hC i _ (hs.1.1 i)).2.1)
    (fun i _ => (hC i _ (hg.1 i)).2.1)

theorem MPR_knap (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (γ0 : ℝ) (hγ : 2 < γ0) (D : ℕ) (hD : 6 ≤ D)
    (hDγ : 2 * (D : ℝ) ≤ ((D : ℝ) - 4) * γ0) :
    IsKnapApprox owner C v (B : ℝ) γ0 (knapF owner C v B D orc) := by
  constructor
  · intro ω c hcC
    have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hcC i)
    unfold knapF
    split_ifs with hex
    · have hs := hex.choose_spec
      set c' := hex.choose
      have hcf' : ∀ i, IsCostFn owner i (c' i) := fun i => hC i _ (hs.1.1 i)
      have hO := horc.2 c' hs.1.1 hs.1.2
      obtain ⟨h0, h1, h2⟩ := knapR_correct owner v hv hxos hmono c' hcf'
        (fun i => hsupC i _ (hs.1.1 i)) _ hO B hB (U1 owner ω) D hD
      have hveq : vStar owner v (B : ℝ) c' (U1 owner ω) = xosGenV1 owner v B c ω := by
        unfold xosGenV1
        exact MPR_vStar_congr owner v _ _ _ _
          (MPR_sameOn_U1 owner ω _ _ hs.2 (fun i _ => (hcf' i).2.1) (fun i _ => (hcf i).2.1))
      rw [hveq] at h1 h2
      unfold KA
      refine ⟨?_, h1⟩
      have hD4 : (0 : ℝ) < (D : ℝ) - 4 := by
        have : (6 : ℝ) ≤ D := by exact_mod_cast hD
        linarith
      have hK0 : (0 : ℝ) ≤ ((knapR (orc c') owner B D D (U1 owner ω) : ℚ) : ℝ) := by
        exact_mod_cast h0
      have hγ0 : 0 < γ0 := by linarith
      rw [div_le_iff₀ hγ0]
      have : ((D : ℝ) - 4) * xosGenV1 owner v (B : ℝ) c ω ≤
          ((D : ℝ) - 4) * (((knapR (orc c') owner B D D (U1 owner ω) : ℚ) : ℝ) * γ0) := by
        calc _ ≤ 2 * D * ((knapR (orc c') owner B D D (U1 owner ω) : ℚ) : ℝ) := h2
          _ ≤ ((D : ℝ) - 4) * γ0 * ((knapR (orc c') owner B D D (U1 owner ω) : ℚ) : ℝ) :=
              mul_le_mul_of_nonneg_right hDγ hK0
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hD4
    · have heq : xosGenV1 owner v (B : ℝ) (fun j => if ω j = false then c j else fun _ => 0) ω =
          xosGenV1 owner v B c ω := by
        unfold xosGenV1
        refine MPR_vStar_congr owner v _ _ _ _ (MPR_sameOn_U1 owner ω _ _ ?_ ?_ ?_)
        · intro i hi; simp [hi]
        · intro i hi; simp [hi]
        · intro i _; exact (hcf i).2.1
      rw [heq]
      have hnn : 0 ≤ xosGenV1 owner v (B : ℝ) c ω :=
        MPR_fmax_nonneg _ _ (fun S => hv.2 S)
      refine ⟨?_, le_refl _⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  · intro ω c c' hcc'
    unfold knapF
    have hp : (fun c'' : Profile n k => GoodC C v c'' ∧ ∀ i, ω i = false → c'' i = c i) =
        (fun c'' => GoodC C v c'' ∧ ∀ i, ω i = false → c'' i = c' i) := by
      funext c''
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => (h2 i hi).trans (hcc' i hi)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => (h2 i hi).trans (hcc' i hi).symm⟩
    have hf : (fun j => if ω j = false then c j else fun _ => (0 : ℝ)) =
        (fun j => if ω j = false then c' j else fun _ => 0) := by
      funext j
      by_cases hj : ω j = false
      · simp [hj, hcc' j hj]
      · simp [hj]
    rw [hf]
    exact MPR_dite_choose _ _ hp (fun c'' : Profile n k => ((KA (orc c'') owner B D D ω : ℚ) : ℝ))
      _ _ rfl

theorem MPR_sel (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (D : ℕ) (hD : 6 ≤ D) :
    IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) (knapF owner C v B D orc)
      (selF owner C v B D orc) := by
  intro ω c hcC hpos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  unfold selF
  split_ifs with hg h
  · rw [MPR_knapF_good owner C hC v hv B hB orc horc D ω c hg]
    have hO := horc.2 c hg.1 hg.2
    have hcf : ∀ i, IsCostFn owner i (c i) := fun i => hC i _ (hcC i)
    obtain ⟨h0, -, -⟩ := knapR_correct owner v hv hxos hmono c hcf
      (fun i => hsupC i _ (hcC i)) _ hO B hB (U1 owner ω) D hD
    have hK : 0 ≤ KA (orc c) owner B D D ω := h0
    have := MPR_ansCD owner v hv c _ hO (KA (orc c) owner B D D ω / (B + B))
      (KA (orc c) owner B D D ω / 2) (div_nonneg hK (by linarith)) (div_nonneg hK (by norm_num))
      (U2 owner ω)
    unfold selA
    have e1 : (((KA (orc c) owner B D D ω / (B + B)) : ℚ) : ℝ) =
        1 / 2 * ((KA (orc c) owner B D D ω : ℚ) : ℝ) / B := by
      push_cast; field_simp; ring
    have e2 : (((KA (orc c) owner B D D ω / 2) : ℚ) : ℝ) =
        1 / 2 * ((KA (orc c) owner B D D ω : ℚ) : ℝ) := by
      push_cast; ring
    rw [e1, e2] at this
    exact this
  · exact h.choose_spec
  · exfalso
    apply h
    set V : ℝ := 1 / 2 * knapF owner C v B D orc ω c
    set κ : ℝ := 1 / 2 * knapF owner C v B D orc ω c / B
    have hne : ((U2 owner ω).powerset.filter (fun S => v S ≤ V)).Nonempty :=
      ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by rw [hv.1]; simp only [V]; positivity⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun S => v S - κ * totalCost owner c S) hne
    rw [mem_filter, mem_powerset] at hS
    refine ⟨S, hS.1, hS.2, fun T hT hTv => hmax T ?_⟩
    rw [mem_filter, mem_powerset]
    exact ⟨hT, hTv⟩

theorem MPR_vStar_G (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (i : Fin k) :
    vStar owner v B c (G owner i) = optOf owner v B i (c i) := by
  unfold vStar optOf
  congr 1
  refine filter_congr (fun S hS => ?_)
  rw [MPR_totalCost_G owner c hc i S (mem_powerset.mp hS)]

theorem MPR_apx (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (γ0 : ℝ) (hγ : 2 < γ0) (D : ℕ) (hD : 6 ≤ D)
    (hDγ : 2 * (D : ℝ) ≤ ((D : ℝ) - 4) * γ0) :
    IsOptApprox owner C v (B : ℝ) γ0 (apxF owner C v B D orc) := by
  intro i ci _
  have hγ0 : 0 < γ0 := by linarith
  unfold apxF
  split_ifs with hex
  · have hs := hex.choose_spec
    set c' := hex.choose
    have hcf' : ∀ i, IsCostFn owner i (c' i) := fun i => hC i _ (hs.1.1 i)
    have hO := horc.2 c' hs.1.1 hs.1.2
    obtain ⟨h0, h1, h2⟩ := knapR_correct owner v hv hxos hmono c' hcf'
      (fun i => hsupC i _ (hs.1.1 i)) _ hO B hB (G owner i) D hD
    rw [MPR_vStar_G owner v _ c' hcf' i, hs.2] at h1 h2
    unfold apxR
    refine ⟨?_, h1⟩
    have hD4 : (0 : ℝ) < (D : ℝ) - 4 := by
      have : (6 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    have hK0 : (0 : ℝ) ≤ ((knapR (orc c') owner B D D (G owner i) : ℚ) : ℝ) := by
      exact_mod_cast h0
    rw [div_le_iff₀ hγ0]
    have : ((D : ℝ) - 4) * optOf owner v (B : ℝ) i ci ≤
        ((D : ℝ) - 4) * (((knapR (orc c') owner B D D (G owner i) : ℚ) : ℝ) * γ0) := by
      calc _ ≤ 2 * D * ((knapR (orc c') owner B D D (G owner i) : ℚ) : ℝ) := h2
        _ ≤ ((D : ℝ) - 4) * γ0 * ((knapR (orc c') owner B D D (G owner i) : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_right hDγ hK0
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hD4
  · have hnn : 0 ≤ optOf owner v (B : ℝ) i ci := MPR_fmax_nonneg _ _ (fun S => hv.2 S)
    refine ⟨?_, le_refl _⟩
    rw [div_le_iff₀ hγ0]
    nlinarith

theorem MPR_m1 (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℚ) (hB : 0 < B)
    (orc : Profile n k → Oracle) (horc : IsCDemandOracleFamily owner C v orc) :
    IsM1Sel owner C v (B : ℝ) (m1F owner C v B orc) := by
  intro i Val hVal ci _
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  unfold m1F
  split_ifs with hex h'
  · have hs := hex.choose_spec
    set x := hex.choose
    have hcf' : ∀ i, IsCostFn owner i (x.2 i) := fun i => hC i _ (hs.2.1.1 i)
    have hO := horc.2 x.2 hs.2.1.1 hs.2.1.2
    have hq : (0 : ℚ) ≤ x.1 := by
      have : (0 : ℝ) ≤ (x.1 : ℝ) := by rw [hs.1]; exact hVal.le
      exact_mod_cast this
    have hcd := MPR_ansCD owner v hv x.2 _ hO (x.1 / (B + B)) (x.1 / 2)
      (div_nonneg hq (by linarith)) (div_nonneg hq (by norm_num)) (G owner i)
    have e1 : (((x.1 / (B + B)) : ℚ) : ℝ) = Val / (2 * B) := by
      push_cast; rw [hs.1]; ring
    have e2 : (((x.1 / 2) : ℚ) : ℝ) = Val / 2 := by
      push_cast; rw [hs.1]
    rw [e1, e2] at hcd
    unfold m1R
    obtain ⟨hsub, hle, hmax⟩ := hcd
    refine ⟨hsub, hle, fun S hS hSv => ?_⟩
    have := hmax S hS hSv
    rwa [MPR_totalCost_G owner x.2 hcf' i S hS,
      MPR_totalCost_G owner x.2 hcf' i _ hsub, hs.2.2] at this
  · exact h'.choose_spec
  · exfalso
    apply h'
    have hne : ((G owner i).powerset.filter (fun S => v S ≤ Val / 2)).Nonempty :=
      ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by rw [hv.1]; positivity⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun S => v S - Val / (2 * B) * ci S) hne
    rw [mem_filter, mem_powerset] at hS
    refine ⟨S, hS.1, hS.2, fun T hT hTv => hmax T ?_⟩
    rw [mem_filter, mem_powerset]
    exact ⟨hT, hTv⟩

def MPR_Inv (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (i : Fin k) (Val : ℝ)
    (ci : CostFn n) (st : Option (Fin n)) (acc : List (Fin n)) : Prop :=
  (st = none → ∀ e ∈ acc, ¬ (owner e = i ∧ ¬ v {e} < Val / 8)) ∧
  ∀ g, st = some g → (owner g = i ∧ ¬ v {g} < Val / 8) ∧
    ∀ e ∈ acc, (owner e = i ∧ ¬ v {e} < Val / 8) → ci {g} ≤ ci {e}

theorem MPR_fold_gen {α β : Type _} (I : α → List β → Prop) (f : α → β → α)
    (hf : ∀ st acc a, I st acc → I (f st a) (acc ++ [a])) (l : List β) :
    ∀ (acc : List β) (st : α), I st acc → I (l.foldl f st) (acc ++ l) := by
  induction l with
  | nil => intro acc st h; simpa using h
  | cons a l ih =>
    intro acc st h
    rw [List.foldl_cons]
    have := ih (acc ++ [a]) _ (hf st acc a h)
    simpa using this

theorem MPR_inv_step (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (i : Fin k) (Val : ℝ)
    (ci : CostFn n) (st : Option (Fin n)) (acc : List (Fin n)) (a : Fin n)
    (h : MPR_Inv owner v i Val ci st acc) :
    MPR_Inv owner v i Val ci ((fun st f =>
        if owner f = i ∧ ¬ v {f} < Val / 8 then
          (match st with
           | none => some f
           | some g => if ci {f} < ci {g} then some f else some g)
        else st) st a) (acc ++ [a]) := by
    obtain ⟨hn, hs⟩ := h
    dsimp only
    by_cases ha : owner a = i ∧ ¬ v {a} < Val / 8
    · rw [if_pos ha]
      cases st with
      | none =>
        refine ⟨fun h => by simp at h, fun g hg => ?_⟩
        simp only [Option.some.injEq] at hg
        subst hg
        refine ⟨ha, fun e he hq => ?_⟩
        rw [List.mem_append] at he
        rcases he with he | he
        · exact absurd hq (hn rfl e he)
        · simp only [List.mem_singleton] at he; rw [he]
      | some g0 =>
        obtain ⟨hg0, hg0m⟩ := hs g0 rfl
        dsimp only
        split_ifs with hlt
        · refine ⟨fun h => by simp at h, fun g hg => ?_⟩
          simp only [Option.some.injEq] at hg
          subst hg
          refine ⟨ha, fun e he hq => ?_⟩
          rw [List.mem_append] at he
          rcases he with he | he
          · exact le_trans hlt.le (hg0m e he hq)
          · simp only [List.mem_singleton] at he; rw [he]
        · refine ⟨fun h => by simp at h, fun g hg => ?_⟩
          simp only [Option.some.injEq] at hg
          subst hg
          refine ⟨hg0, fun e he hq => ?_⟩
          rw [List.mem_append] at he
          rcases he with he | he
          · exact hg0m e he hq
          · simp only [List.mem_singleton] at he; rw [he]; exact not_lt.mp hlt
    · rw [if_neg ha]
      refine ⟨fun h e he => ?_, fun g hg => ?_⟩
      · rw [List.mem_append] at he
        rcases he with he | he
        · exact hn h e he
        · simp only [List.mem_singleton] at he; rw [he]; exact ha
      · obtain ⟨h1, h2⟩ := hs g hg
        refine ⟨h1, fun e he hq => ?_⟩
        rw [List.mem_append] at he
        rcases he with he | he
        · exact h2 e he hq
        · simp only [List.mem_singleton] at he; rw [he] at hq; exact absurd hq ha

theorem MPR_m2 (hn : 0 < n) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) : IsM2Sel owner C v (m2F hn owner v) := by
  intro i Val ci _ hex
  have hI := MPR_fold_gen (MPR_Inv owner v i Val ci) _
    (MPR_inv_step owner v i Val ci) (List.finRange n) [] none
    ⟨fun _ e he => by simp at he, fun g hg => by simp at hg⟩
  simp only [List.nil_append] at hI
  have hG : ∀ e, e ∈ G owner i ↔ owner e = i := by
    intro e; simp [G]
  unfold m2F
  unfold m2Fo
  obtain ⟨hnone, hsome⟩ := hI
  cases hst : (List.finRange n).foldl (fun st f =>
        if owner f = i ∧ ¬ v {f} < Val / 8 then
          (match st with
           | none => some f
           | some g => if ci {f} < ci {g} then some f else some g)
        else st) none with
  | none =>
    exfalso
    obtain ⟨e, he, hv⟩ := hex
    exact hnone hst e (List.mem_finRange e) ⟨(hG e).mp he, not_lt.mpr hv⟩
  | some g =>
    obtain ⟨⟨hg1, hg2⟩, hgm⟩ := hsome g hst
    simp only [Option.getD_some]
    refine ⟨(hG g).mpr hg1, not_lt.mp hg2, fun e he hv => ?_⟩
    exact hgm e (List.mem_finRange e) ⟨(hG e).mp he, not_lt.mpr hv⟩

end MPR

variable {n k : ℕ}

theorem mech511_props (hn : 0 < n) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (hsupC : ∀ i, ∀ ci ∈ C i, IsSuperadditive ci)
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℚ) (hB : 0 < B) (orc : Profile n k → Oracle)
    (horc : IsCDemandOracleFamily owner C v orc) (γ0 : ℝ) (hγ : 2 < γ0) (D : ℕ) (hD : 6 ≤ D)
    (hDγ : 2 * (D : ℝ) ≤ ((D : ℝ) - 4) * γ0) :
    IsKnapApprox owner C v (B : ℝ) γ0 (knapF owner C v B D orc) ∧
    IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) (knapF owner C v B D orc) (selF owner C v B D orc) ∧
    IsOptApprox owner C v (B : ℝ) γ0 (apxF owner C v B D orc) ∧
    IsM1Sel owner C v (B : ℝ) (m1F owner C v B orc) ∧
    IsM2Sel owner C v (m2F hn owner v) :=
  ⟨MPR_knap owner C hC hsupC v hv hxos hmono B hB orc horc γ0 hγ D hD hDγ,
   MPR_sel owner C hC hsupC v hv hxos hmono B hB orc horc D hD,
   MPR_apx owner C hC hsupC v hv hxos hmono B hB orc horc γ0 hγ D hD hDγ,
   MPR_m1 owner C hC v hv B hB orc horc,
   MPR_m2 hn owner C v⟩

end P511


def MBFM511_C2_marker : ℕ := 0


