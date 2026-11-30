-- Prove2me | Definitions.hex_b2.hex_4a.Def_CCT_TM_SCCA
-- name    : CCT_TM_SCCA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:00.715318+00:00
-- url     : https://prove2.me/theorems/b24ac87e-4ee9-581c-9ac8-3aa014f777e4
-- title:
--   Kosaraju strongly connected components, part 1
-- statement:
--   First half of a verified iterative Kosaraju algorithm on CSR adjacency arrays: program, phase-one depth-first search with finish order.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def sccI : Fin NV := 8
def sccSP : Fin NV := 9
def sccCNT : Fin NV := 10
def sccL : Fin NV := 11
def sccX : Fin NV := 12
def sccP : Fin NV := 13
def sccT : Fin NV := 14
def sccY : Fin NV := 15
def sccC : Fin NV := 16
def sccD : Fin NV := 17
def sccZ : Fin NV := 18
def sccU : Fin NV := 19

def sccInit : HS := hfor sccI sccC vN vONE (seqs [.setc sccZ 0, .aset aCol sccI sccZ])

def sccPushRoot : HS :=
  seqs [.setc sccT 1, .aset aCol sccI sccT, .aset aStk sccSP sccI, .add sccSP sccSP vONE,
        .aget sccT aQS sccI, .aset aPtr sccI sccT]

def sccRoot : HS :=
  seqs [.aget sccT aCol sccI, .sub sccD sccT vONE, .ite sccD sccPushRoot .skip,
        .add sccI sccI vONE]

def sccPushY : HS :=
  seqs [.setc sccT 1, .aset aCol sccY sccT, .aset aStk sccSP sccY, .add sccSP sccSP vONE,
        .aget sccT aQS sccY, .aset aPtr sccY sccT]

def sccEdge : HS :=
  seqs [.add sccU sccP vONE, .aset aPtr sccX sccU, .aget sccT aQA sccP,
        .ite sccT (.setc sccT 0) .skip, .aget sccY aET sccT, .aget sccT aCol sccY,
        .sub sccD sccT vONE, .ite sccD sccPushY .skip]

def sccPop : HS :=
  seqs [.setc sccT 2, .aset aCol sccX sccT, .aset aFin sccCNT sccX, .add sccCNT sccCNT vONE,
        .sub sccSP sccSP vONE]

def sccDfs : HS :=
  seqs [.sub sccU sccSP vONE, .aget sccX aStk sccU, .aget sccP aPtr sccX, .add sccU sccX vONE,
        .aget sccT aQS sccU, .sub sccD sccP sccT, .ite sccD sccEdge sccPop]

def sccBody1 : HS :=
  seqs [.setc sccZ 0, .sub sccD sccZ sccSP, .ite sccD sccDfs sccRoot,
        .sub sccC sccI vN, .sub sccC sccC sccSP]

def sccPhase1 : HS :=
  seqs [.setc sccI 0, .setc sccSP 0, .setc sccCNT 0, .sub sccC sccI vN, .sub sccC sccC sccSP,
        .loop sccC sccBody1]

def sccStart : HS :=
  seqs [.mov sccL sccX, .aset aComp sccX sccX, .setc sccT 3, .aset aCol sccX sccT,
        .aset aStk sccSP sccX, .add sccSP sccSP vONE, .aget sccT aRS sccX, .aset aPtr sccX sccT]

def sccK : HS :=
  seqs [.sub sccI sccI vONE, .aget sccX aFin sccI, .aget sccT aCol sccX, .setc sccU 3,
        .sub sccD sccT sccU, .ite sccD sccStart .skip]

def sccRPush : HS :=
  seqs [.aset aComp sccY sccL, .setc sccT 3, .aset aCol sccY sccT, .aset aStk sccSP sccY,
        .add sccSP sccSP vONE, .aget sccT aRS sccY, .aset aPtr sccY sccT]

def sccREdge : HS :=
  seqs [.add sccU sccP vONE, .aset aPtr sccX sccU, .aget sccT aRA sccP,
        .ite sccT (.setc sccT 0) .skip, .aget sccY aEF sccT, .aget sccT aCol sccY,
        .setc sccU 3, .sub sccD sccT sccU, .ite sccD sccRPush .skip]

def sccRPop : HS :=
  seqs [.setc sccT 4, .aset aCol sccX sccT, .sub sccSP sccSP vONE]

def sccRDfs : HS :=
  seqs [.sub sccU sccSP vONE, .aget sccX aStk sccU, .aget sccP aPtr sccX, .add sccU sccX vONE,
        .aget sccT aRS sccU, .sub sccD sccP sccT, .ite sccD sccREdge sccRPop]

def sccBody2 : HS :=
  seqs [.setc sccZ 0, .sub sccD sccZ sccSP, .ite sccD sccRDfs sccK,
        .setc sccZ 0, .sub sccC sccZ sccI, .sub sccC sccC sccSP]

def sccPhase2 : HS :=
  seqs [.mov sccI sccCNT, .setc sccZ 0, .sub sccC sccZ sccI, .sub sccC sccC sccSP,
        .loop sccC sccBody2]

def sccProg0 : HS := seqs [sccInit, sccPhase1, sccPhase2]

def sccFrm (A B : ISt) : Prop :=
  B.e = A.e ∧ (∀ z : Fin NV, (z.val < 8 ∨ 20 ≤ z.val) → B.v z = A.v z) ∧
  (∀ t l, t ≠ aComp → t ≠ aCol → t ≠ aStk → t ≠ aPtr → t ≠ aFin → B.a t l = A.a t l)

theorem scc_frm_refl (A : ISt) : sccFrm A A := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem scc_frm_trans {A B C : ISt} (h1 : sccFrm A B) (h2 : sccFrm B C) : sccFrm A C :=
  ⟨h2.1.trans h1.1, fun z hz => (h2.2.1 z hz).trans (h1.2.1 z hz),
   fun t l a b c d e => (h2.2.2 t l a b c d e).trans (h1.2.2 t l a b c d e)⟩

def sccPost1 (n : ℕ) (A B : ISt) (i sp cnt : ℕ) (fc fs fp ff : ℕ → ℤ) : Prop :=
  B.v sccI = i ∧ B.v sccSP = sp ∧ B.v sccCNT = cnt ∧ B.v sccC = (i : ℤ) - n - sp ∧ sccFrm A B ∧
  (∀ l, B.a aCol l = fc l) ∧ (∀ l, B.a aStk l = fs l) ∧ (∀ l, B.a aPtr l = fp l) ∧
  (∀ l, B.a aFin l = ff l)

def sccPost2 (A B : ISt) (k sp : ℕ) (L : ℤ) (fc fm fs fp : ℕ → ℤ) : Prop :=
  B.v sccI = k ∧ B.v sccSP = sp ∧ B.v sccL = L ∧ B.v sccC = 0 - (k : ℤ) - sp ∧ sccFrm A B ∧
  (∀ l, B.a aCol l = fc l) ∧ (∀ l, B.a aComp l = fm l) ∧ (∀ l, B.a aStk l = fs l) ∧
  (∀ l, B.a aPtr l = fp l) ∧ (∀ l, B.a aFin l = A.a aFin l)

theorem scc_frv (z : Fin NV) (hz : z.val < 8 ∨ 20 ≤ z.val) :
    z ≠ 8 ∧ z ≠ 9 ∧ z ≠ 10 ∧ z ≠ 11 ∧ z ≠ 12 ∧ z ≠ 13 ∧ z ≠ 14 ∧ z ≠ 15 ∧ z ≠ 16 ∧ z ≠ 17 ∧
    z ≠ 18 ∧ z ≠ 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hz <;> decide

theorem scc_wcost1 : wcost sccBody1 ≤ 400 := by decide
theorem scc_wcost2 : wcost sccBody2 ≤ 400 := by decide

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem scc_b1_pushroot (K M n : ℕ) (A : ISt) (i cnt q : ℕ)
    (hR : 100 + 32 * M + 64 ≤ K) (hnM : n + 1 ≤ M) (hqM : q ≤ M)
    (hi : A.v sccI = i) (hsp : A.v sccSP = 0) (hcnt : A.v sccCNT = cnt) (hn : A.v vN = n)
    (hone : A.v vONE = 1) (hin : i < n)
    (hcol : A.a aCol i = 0) (hq : A.a aQS i = q) :
    wp K sccBody1 (fun B => sccPost1 n A B (i + 1) 1 cnt
      (fun l => if l = i then 1 else A.a aCol l)
      (fun l => if l = 0 then (i : ℤ) else A.a aStk l)
      (fun l => if l = i then (q : ℤ) else A.a aPtr l)
      (A.a aFin)) A := by
  simp only [sccBody1, sccDfs, sccEdge, sccPushY, sccPop, sccRoot, sccPushRoot, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, vN, vONE, aCol, aStk, aPtr, aQS, aFin, aQA, aET, IWin,
    sccPost1, sccFrm, aComp] at *
  simp [hi, hsp, hcnt, hn, hone, hcol, hq]
  split_ands
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (push_cast; ring)

theorem scc_b1_skiproot (K M n : ℕ) (A : ISt) (i cnt : ℕ) (c : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hnM : n + 1 ≤ M)
    (hi : A.v sccI = i) (hsp : A.v sccSP = 0) (hcnt : A.v sccCNT = cnt) (hn : A.v vN = n)
    (hone : A.v vONE = 1) (hin : i < n)
    (hcol : A.a aCol i = c) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    wp K sccBody1 (fun B => sccPost1 n A B (i + 1) 0 cnt (A.a aCol) (A.a aStk) (A.a aPtr)
      (A.a aFin)) A := by
  simp only [sccBody1, sccDfs, sccEdge, sccPushY, sccPop, sccRoot, sccPushRoot, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, vN, vONE, aCol, aStk, aPtr, aQS, aFin, aQA, aET, IWin,
    sccPost1, sccFrm, aComp] at *
  have hc3 : ¬ c - 1 < 0 := by omega
  simp [hi, hsp, hcnt, hn, hone, hcol, hc3]
  split_ands
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (push_cast; ring)

theorem scc_b1_push (K M n : ℕ) (A : ISt) (i sp cnt x p q1 y qy : ℕ) (qa : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hnM : n + 1 ≤ M) (hq1M : q1 ≤ M) (hqyM : qy ≤ M) (hqaM : qa ≤ M)
    (hi : A.v sccI = i) (hsp : A.v sccSP = sp) (hcnt : A.v sccCNT = cnt) (hn : A.v vN = n)
    (hone : A.v vONE = 1) (hin : i ≤ n) (hspn : sp ≤ n) (hsp0 : 0 < sp)
    (hx : A.a aStk (sp - 1) = x) (hxn : x < n) (hp : A.a aPtr x = p) (hq1 : A.a aQS (x + 1) = q1)
    (hpq : p < q1) (hqa : A.a aQA p = qa) (hy : A.a aET qa.toNat = y) (hyn : y < n)
    (hcol : A.a aCol y = 0) (hqy : A.a aQS y = qy) :
    wp K sccBody1 (fun B => sccPost1 n A B i (sp + 1) cnt
      (fun l => if l = y then 1 else A.a aCol l)
      (fun l => if l = sp then (y : ℤ) else A.a aStk l)
      (fun l => if l = y then (qy : ℤ) else if l = x then (p + 1 : ℤ) else A.a aPtr l)
      (A.a aFin)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  simp only [sccBody1, sccDfs, sccEdge, sccPushY, sccPop, sccRoot, sccPushRoot, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, vN, vONE, aCol, aStk, aPtr, aQS, aFin, aQA, aET, IWin,
    sccPost1, sccFrm, aComp] at *
  by_cases hqa0 : qa < 0
  · have hy0 : A.a 11 0 = y := by rw [Int.toNat_of_nonpos hqa0.le] at hy; exact hy
    simp [hi, hsp, hcnt, hn, hone, hcol, hq1, hx, hp, hqa, hy0, hqy, e1, e2, hqa0, hsp0, hpq]
    split_ands
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (push_cast; ring)
  · simp [hi, hsp, hcnt, hn, hone, hcol, hq1, hx, hp, hqa, hy, hqy, e1, e2, hqa0, hsp0, hpq]
    split_ands
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (push_cast; ring)

theorem scc_b1_skip (K M n : ℕ) (A : ISt) (i sp cnt x p q1 y : ℕ) (qa c : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hnM : n + 1 ≤ M) (hq1M : q1 ≤ M) (hqaM : qa ≤ M)
    (hi : A.v sccI = i) (hsp : A.v sccSP = sp) (hcnt : A.v sccCNT = cnt) (hn : A.v vN = n)
    (hone : A.v vONE = 1) (hin : i ≤ n) (hspn : sp ≤ n) (hsp0 : 0 < sp)
    (hx : A.a aStk (sp - 1) = x) (hxn : x < n) (hp : A.a aPtr x = p) (hq1 : A.a aQS (x + 1) = q1)
    (hpq : p < q1) (hqa : A.a aQA p = qa) (hy : A.a aET qa.toNat = y) (hyn : y < n)
    (hcol : A.a aCol y = c) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    wp K sccBody1 (fun B => sccPost1 n A B i sp cnt (A.a aCol) (A.a aStk)
      (fun l => if l = x then (p + 1 : ℤ) else A.a aPtr l) (A.a aFin)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  have hc3 : ¬ c - 1 < 0 := by omega
  simp only [sccBody1, sccDfs, sccEdge, sccPushY, sccPop, sccRoot, sccPushRoot, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, vN, vONE, aCol, aStk, aPtr, aQS, aFin, aQA, aET, IWin,
    sccPost1, sccFrm, aComp] at *
  by_cases hqa0 : qa < 0
  · have hy0 : A.a 11 0 = y := by rw [Int.toNat_of_nonpos hqa0.le] at hy; exact hy
    simp [hi, hsp, hcnt, hn, hone, hcol, hq1, hx, hp, hqa, hy0, e1, e2, hqa0, hsp0, hpq, hc3]
    split_ands
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (push_cast; ring)
  · simp [hi, hsp, hcnt, hn, hone, hcol, hq1, hx, hp, hqa, hy, e1, e2, hqa0, hsp0, hpq, hc3]
    split_ands
    all_goals first
      | omega
      | (rw [abs_le]; constructor <;> omega)
      | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (push_cast; ring)

theorem scc_b1_pop (K M n : ℕ) (A : ISt) (i sp cnt x p q1 : ℕ)
    (hR : 100 + 32 * M + 64 ≤ K) (hnM : n + 1 ≤ M) (hpM : p ≤ M) (hcM : cnt ≤ M)
    (hi : A.v sccI = i) (hsp : A.v sccSP = sp) (hcnt : A.v sccCNT = cnt) (hn : A.v vN = n)
    (hone : A.v vONE = 1) (hin : i ≤ n) (hspn : sp ≤ n) (hsp0 : 0 < sp)
    (hx : A.a aStk (sp - 1) = x) (hxn : x < n) (hp : A.a aPtr x = p) (hq1 : A.a aQS (x + 1) = q1)
    (hpq : q1 ≤ p) :
    wp K sccBody1 (fun B => sccPost1 n A B i (sp - 1) (cnt + 1)
      (fun l => if l = x then 2 else A.a aCol l) (A.a aStk) (A.a aPtr)
      (fun l => if l = cnt then (x : ℤ) else A.a aFin l)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((x : ℤ) + 1).toNat = x + 1 := by omega
  have e4 : ((sp - 1 : ℕ) : ℤ) = (sp : ℤ) - 1 := by omega
  have hpq' : ¬ (p : ℤ) - q1 < 0 := by omega
  simp only [sccBody1, sccDfs, sccEdge, sccPushY, sccPop, sccRoot, sccPushRoot, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, vN, vONE, aCol, aStk, aPtr, aQS, aFin, aQA, aET, IWin,
    sccPost1, sccFrm, aComp] at *
  simp [hi, hsp, hcnt, hn, hone, hq1, hx, hp, e1, e2, e4, hsp0, hpq']
  split_ands
  all_goals first
    | omega
    | (rw [abs_le]; constructor <;> omega)
    | (intro z hz; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv z hz
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (push_cast; ring)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def sccE (NE : ℕ) (ef et : ℕ → ℕ) (x y : ℕ) : Prop := ∃ i < NE, ef i = x ∧ et i = y

section CSR

variable (n NE : ℕ) (key : ℕ → ℕ) (qs qa : ℕ → ℤ)

structure SccCSR : Prop where
  key_lt : ∀ i < NE, key i < n
  qs_eq : ∀ c ≤ n, qs c = (((List.range NE).filter (fun i => key i < c)).length : ℤ)
  qa_eq : ∀ c < n, (List.range' (qs c).toNat ((qs (c + 1)).toNat - (qs c).toNat)).map
    (fun j => (qa j).toNat) = (List.range NE).filter (fun i => key i = c)

variable {n NE key qs qa}

theorem scc_qs_mono (h : SccCSR n NE key qs qa) {c c' : ℕ} (hc : c ≤ c') (hc' : c' ≤ n) :
    qs c ≤ qs c' := by
  rw [h.qs_eq c (by omega), h.qs_eq c' hc']
  have : ((List.range NE).filter (fun i => key i < c)).length ≤
      ((List.range NE).filter (fun i => key i < c')).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun x _ hx => by simp at hx ⊢; omega)
  exact_mod_cast this

theorem scc_qs_nonneg (h : SccCSR n NE key qs qa) {c : ℕ} (hc : c ≤ n) : 0 ≤ qs c := by
  rw [h.qs_eq c hc]; positivity

theorem scc_qs_zero (h : SccCSR n NE key qs qa) : qs 0 = 0 := by
  rw [h.qs_eq 0 (Nat.zero_le _)]; simp

theorem scc_qs_n (h : SccCSR n NE key qs qa) : qs n = NE := by
  rw [h.qs_eq n le_rfl, List.filter_eq_self.2]
  · simp
  · intro i hi; simp at hi; simpa using h.key_lt i hi

theorem scc_qs_le (h : SccCSR n NE key qs qa) {c : ℕ} (hc : c ≤ n) : qs c ≤ NE := by
  rw [← scc_qs_n h]; exact scc_qs_mono h hc le_rfl

theorem scc_csr_mem (h : SccCSR n NE key qs qa) {c : ℕ} (hc : c < n) {j : ℕ}
    (hj1 : qs c ≤ j) (hj2 : (j : ℤ) < qs (c + 1)) : (qa j).toNat < NE ∧ key (qa j).toNat = c := by
  have h0 := scc_qs_nonneg h (c := c) (by omega)
  have hm : (qa j).toNat ∈ (List.range' (qs c).toNat ((qs (c + 1)).toNat - (qs c).toNat)).map
      (fun j => (qa j).toNat) := by
    apply List.mem_map_of_mem
    rw [List.mem_range'_1]; omega
  rw [h.qa_eq c hc] at hm
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  exact hm

theorem scc_csr_cover (h : SccCSR n NE key qs qa) {e : ℕ} (he : e < NE) :
    ∃ j : ℕ, qs (key e) ≤ j ∧ (j : ℤ) < qs (key e + 1) ∧ (qa j).toNat = e := by
  have hk := h.key_lt e he
  have hm : e ∈ (List.range NE).filter (fun i => key i = key e) := by simp [he]
  rw [← h.qa_eq _ hk, List.mem_map] at hm
  obtain ⟨j, hj, e'⟩ := hm
  rw [List.mem_range'_1] at hj
  have h0 := scc_qs_nonneg h (c := key e) (by omega)
  have h1 := scc_qs_mono h (c := key e) (c' := key e + 1) (by omega) (by omega)
  exact ⟨j, by omega, by omega, e'⟩

def sccDeg (qs : ℕ → ℤ) (c : ℕ) : ℕ := (qs (c + 1) - qs c).toNat

theorem scc_deg_sum (h : SccCSR n NE key qs qa) : ∑ c ∈ Finset.range n, sccDeg qs c = NE := by
  have e1 : ∀ c ∈ Finset.range n, ((sccDeg qs c : ℕ) : ℤ) = qs (c + 1) - qs c := by
    intro c hc
    rw [Finset.mem_range] at hc
    have := scc_qs_mono h (c := c) (c' := c + 1) (by omega) (by omega)
    unfold sccDeg; omega
  have : ((∑ c ∈ Finset.range n, sccDeg qs c : ℕ) : ℤ) = NE := by
    push_cast
    rw [Finset.sum_congr rfl e1, Finset.sum_range_sub (fun c => qs c) n, scc_qs_n h, scc_qs_zero h]
    simp
  exact_mod_cast this

end CSR

theorem scc_sum_upd (n y : ℕ) (f g : ℕ → ℕ) (hy : y < n) (h : ∀ z, z ≠ y → g z = f z) :
    ∑ z ∈ Finset.range n, g z + f y = ∑ z ∈ Finset.range n, f z + g y := by
  have hy' : y ∈ Finset.range n := Finset.mem_range.2 hy
  rw [← Finset.add_sum_erase _ f hy', ← Finset.add_sum_erase _ g hy']
  have : ∑ z ∈ (Finset.range n).erase y, g z = ∑ z ∈ (Finset.range n).erase y, f z :=
    Finset.sum_congr rfl (fun z hz => h z (Finset.ne_of_mem_erase hz))
  rw [this]; ring

theorem scc_inj_le (m n : ℕ) (f : ℕ → ℕ) (hf : ∀ p < m, f p < n)
    (hinj : ∀ p < m, ∀ q < m, f p = f q → p = q) : m ≤ n := by
  have := Finset.card_le_card_of_injOn f (s := Finset.range m) (t := Finset.range n)
    (fun p hp => by simp only [Finset.coe_range, Set.mem_Iio] at hp ⊢; exact hf p hp)
    (fun p hp q hq e => by
      simp only [Finset.coe_range, Set.mem_Iio] at hp hq; exact hinj p hp q hq e)
  simpa using this

section Paths

variable {E : ℕ → ℕ → Prop}

theorem scc_exit (P : ℕ → Prop) {u v : ℕ} (h : Relation.ReflTransGen E u v) (hu : P u)
    (hv : ¬ P v) : ∃ a b, Relation.ReflTransGen E u a ∧ P a ∧ E a b ∧ ¬ P b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hu hv
  | @head a b hab _ ih =>
    by_cases hb : P b
    · obtain ⟨a', b', h1, h2, h3, h4⟩ := ih hb
      exact ⟨a', b', Relation.ReflTransGen.head hab h1, h2, h3, h4⟩
    · exact ⟨a, b, Relation.ReflTransGen.refl, hu, hab, hb⟩

theorem scc_back (S : ℕ → Prop) {x : ℕ}
    (hS : ∀ a b, E a b → S b → Relation.ReflTransGen E x a → S a) (hx : S x) :
    ∀ y, Relation.ReflTransGen E y x → Relation.ReflTransGen E x y → S y := by
  intro y hyx
  induction hyx using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact hx
  | @head a b hab _ ih =>
    intro hxa
    exact hS a b hab (ih (Relation.ReflTransGen.tail hxa hab)) hxa

theorem scc_chain (stk : ℕ → ℤ) (sp : ℕ)
    (h : ∀ p, p + 1 < sp → E (stk p).toNat (stk (p + 1)).toNat) :
    ∀ q, q < sp → ∀ p ≤ q, Relation.ReflTransGen E (stk p).toNat (stk q).toNat := by
  intro q
  induction q with
  | zero => intro _ p hp; have : p = 0 := by omega
            subst this; exact Relation.ReflTransGen.refl
  | succ q ih =>
    intro hq p hp
    rcases Nat.eq_or_lt_of_le hp with e | lt
    · subst e; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (ih (by omega) p (by omega)) (h q hq)

end Paths

theorem scc_rtg_lt {NE n : ℕ} {ef et : ℕ → ℕ} (het : ∀ i < NE, et i < n) {u v : ℕ} (hu : u < n)
    (h : Relation.ReflTransGen (sccE NE ef et) u v) : v < n := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => obtain ⟨i, hi, _, rfl⟩ := hbc; exact het i hi

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section Phase1

variable (n NE : ℕ) (ef et : ℕ → ℕ) (qs qa : ℕ → ℤ)

structure SccI1 (col stk ptr fin : ℕ → ℤ) (i sp cnt : ℕ) : Prop where
  i_le : i ≤ n
  col3 : ∀ x < n, col x = 0 ∨ col x = 1 ∨ col x = 2
  stk_ok : ∀ p < sp, ∃ s < n, stk p = s ∧ col s = 1
  stk_inj : ∀ p < sp, ∀ q < sp, stk p = stk q → p = q
  gray_stk : ∀ x < n, col x = 1 → ∃ p < sp, stk p = x
  chain : ∀ p, p + 1 < sp → sccE NE ef et (stk p).toNat (stk (p + 1)).toNat
  ptr_ok : ∀ x < n, col x = 1 → qs x ≤ ptr x ∧ ptr x ≤ qs (x + 1) ∧
    ∀ j : ℕ, qs x ≤ j → (j : ℤ) < ptr x → col (et (qa j).toNat) ≠ 0
  black : ∀ x < n, col x = 2 → ∀ e < NE, ef e = x → col (et e) ≠ 0
  fin_ok : ∀ q < cnt, ∃ b < n, fin q = b ∧ col b = 2
  fin_inj : ∀ p < cnt, ∀ q < cnt, fin p = fin q → p = q
  fin_all : ∀ x < n, col x = 2 → ∃ q < cnt, fin q = x
  roots : ∀ x < i, col x ≠ 0
  key : ∀ u < n, col u = 2 → ∀ v, Relation.ReflTransGen (sccE NE ef et) u v →
    ∃ w, Relation.ReflTransGen (sccE NE ef et) u w ∧ Relation.ReflTransGen (sccE NE ef et) w u ∧
      (col w = 1 ∨ (col v = 2 ∧ col w = 2 ∧
        ∃ p q, p ≤ q ∧ q < cnt ∧ fin p = v ∧ fin q = w))

variable {n NE ef et qs qa}

def SccMono (col col' : ℕ → ℤ) : Prop := ∀ z, col' z = col z ∨ (col z = 0 ∧ col' z = 1)

theorem scc_mono_ne0 {col col' : ℕ → ℤ} (h : SccMono col col') {z : ℕ} (hz : col z ≠ 0) :
    col' z = col z := by
  rcases h z with h | h
  · exact h
  · exact absurd h.1 hz

theorem scc_mono_2 {col col' : ℕ → ℤ} (h : SccMono col col') {z : ℕ} (hz : col' z = 2) :
    col z = 2 := by
  rcases h z with h | h
  · rw [← h]; exact hz
  · rw [h.2] at hz; norm_num at hz

theorem scc_mono_key {col col' fin : ℕ → ℤ} {cnt : ℕ}
    (hm : SccMono col col')
    (hk : ∀ u < n, col u = 2 → ∀ v, Relation.ReflTransGen (sccE NE ef et) u v →
      ∃ w, Relation.ReflTransGen (sccE NE ef et) u w ∧ Relation.ReflTransGen (sccE NE ef et) w u ∧
        (col w = 1 ∨ (col v = 2 ∧ col w = 2 ∧
          ∃ p q, p ≤ q ∧ q < cnt ∧ fin p = v ∧ fin q = w))) :
    ∀ u < n, col' u = 2 → ∀ v, Relation.ReflTransGen (sccE NE ef et) u v →
      ∃ w, Relation.ReflTransGen (sccE NE ef et) u w ∧ Relation.ReflTransGen (sccE NE ef et) w u ∧
        (col' w = 1 ∨ (col' v = 2 ∧ col' w = 2 ∧
          ∃ p q, p ≤ q ∧ q < cnt ∧ fin p = v ∧ fin q = w)) := by
  intro u hu hcu v hv
  obtain ⟨w, h1, h2, h3⟩ := hk u hu (scc_mono_2 hm hcu) v hv
  refine ⟨w, h1, h2, ?_⟩
  rcases h3 with h3 | ⟨h3, h4, h5⟩
  · left; rw [scc_mono_ne0 hm (by rw [h3]; norm_num), h3]
  · right
    exact ⟨by rw [scc_mono_ne0 hm (by rw [h3]; norm_num), h3],
      by rw [scc_mono_ne0 hm (by rw [h4]; norm_num), h4], h5⟩

theorem scc_I1_sp_le {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) : sp ≤ n := by
  refine scc_inj_le sp n (fun p => (stk p).toNat) (fun p hp => ?_) (fun p hp q hq e => ?_)
  · obtain ⟨s, hs, e, _⟩ := h.stk_ok p hp; simp only [e, Int.toNat_natCast]; exact hs
  · obtain ⟨s, hs, e1, _⟩ := h.stk_ok p hp
    obtain ⟨s', hs', e2, _⟩ := h.stk_ok q hq
    simp only [e1, e2, Int.toNat_natCast] at e
    exact h.stk_inj p hp q hq (by rw [e1, e2, e])

theorem scc_I1_cnt_le {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) : cnt ≤ n := by
  refine scc_inj_le cnt n (fun p => (fin p).toNat) (fun p hp => ?_) (fun p hp q hq e => ?_)
  · obtain ⟨s, hs, e, _⟩ := h.fin_ok p hp; simp only [e, Int.toNat_natCast]; exact hs
  · obtain ⟨s, hs, e1, _⟩ := h.fin_ok p hp
    obtain ⟨s', hs', e2, _⟩ := h.fin_ok q hq
    simp only [e1, e2, Int.toNat_natCast] at e
    exact h.fin_inj p hp q hq (by rw [e1, e2, e])

theorem scc_I1_init (col stk ptr fin : ℕ → ℤ)
    (h0 : ∀ x < n, col x = 0) : SccI1 n NE ef et qs qa col stk ptr fin 0 0 0 := by
  refine ⟨Nat.zero_le _, fun x hx => Or.inl (h0 x hx), fun p hp => absurd hp (by omega),
    fun p hp => absurd hp (by omega), fun x hx hc => by rw [h0 x hx] at hc; norm_num at hc,
    fun p hp => absurd hp (by omega), fun x hx hc => by rw [h0 x hx] at hc; norm_num at hc,
    fun x hx hc => by rw [h0 x hx] at hc; norm_num at hc, fun p hp => absurd hp (by omega),
    fun p hp => absurd hp (by omega), fun x hx hc => by rw [h0 x hx] at hc; norm_num at hc,
    fun x hx => absurd hx (by omega), fun u hu hc => by rw [h0 u hu] at hc; norm_num at hc⟩

section Steps

variable (hq : SccCSR n NE ef qs qa) (het : ∀ i < NE, et i < n)
include hq het

theorem scc_I1_pushroot {col stk ptr fin : ℕ → ℤ} {i cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i 0 cnt) (hi : i < n) (hc : col i = 0) :
    SccI1 n NE ef et qs qa (fun l => if l = i then 1 else col l)
      (fun l => if l = 0 then (i : ℤ) else stk l) (fun l => if l = i then qs i else ptr l)
      fin (i + 1) 1 cnt := by
  have hng : ∀ x < n, col x ≠ 1 := fun x hx hc1 => by
    obtain ⟨p, hp, _⟩ := h.gray_stk x hx hc1; omega
  have hm : SccMono col (fun l => if l = i then 1 else col l) := fun z => by
    by_cases hz : z = i
    · subst hz; right; simp [hc]
    · left; simp [hz]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.fin_inj, ?_, ?_, scc_mono_key hm h.key⟩
  · intro x hx; by_cases hxi : x = i
    · simp [hxi]
    · simp only [hxi, if_false]; exact h.col3 x hx
  · intro p hp; exact ⟨i, hi, by simp [show p = 0 by omega], by simp⟩
  · intro p hp q hq' _; omega
  · intro x hx hc1; by_cases hxi : x = i
    · exact ⟨0, by omega, by simp [hxi]⟩
    · simp only [hxi, if_false] at hc1; exact absurd hc1 (hng x hx)
  · intro p hp; omega
  · intro x hx hc1; by_cases hxi : x = i
    · subst hxi
      simp only [if_true]
      refine ⟨le_rfl, scc_qs_mono hq (by omega) (by omega), fun j hj1 hj2 => by omega⟩
    · simp only [hxi, if_false] at hc1; exact absurd hc1 (hng x hx)
  · intro x hx hc2 e he hef
    have hx2 := scc_mono_2 hm hc2
    have := h.black x hx hx2 e he hef
    rw [scc_mono_ne0 hm this]; exact this
  · intro q hq'
    obtain ⟨b, hb, e, hcb⟩ := h.fin_ok q hq'
    exact ⟨b, hb, e, by rw [scc_mono_ne0 hm (by rw [hcb]; norm_num), hcb]⟩
  · intro x hx hc2; exact h.fin_all x hx (scc_mono_2 hm hc2)
  · intro x hx; by_cases hxi : x = i
    · simp [hxi]
    · simp only [hxi, if_false]; exact h.roots x (by omega)

theorem scc_I1_skiproot {col stk ptr fin : ℕ → ℤ} {i cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i 0 cnt) (hi : i < n) (hc : col i ≠ 0) :
    SccI1 n NE ef et qs qa col stk ptr fin (i + 1) 0 cnt := by
  refine ⟨by omega, h.col3, h.stk_ok, h.stk_inj, h.gray_stk, h.chain, h.ptr_ok, h.black, h.fin_ok,
    h.fin_inj, h.fin_all, ?_, h.key⟩
  intro x hx; by_cases hxi : x = i
  · subst hxi; exact hc
  · exact h.roots x (by omega)

theorem scc_I1_top {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) (hsp : 0 < sp) :
    ∃ x < n, stk (sp - 1) = x ∧ col x = 1 ∧ ∃ p : ℕ, ptr x = p ∧ qs x ≤ p ∧ (p : ℤ) ≤ qs (x + 1) := by
  obtain ⟨x, hx, e, hc⟩ := h.stk_ok (sp - 1) (by omega)
  obtain ⟨h1, h2, _⟩ := h.ptr_ok x hx hc
  have h0 := scc_qs_nonneg hq (c := x) (by omega)
  exact ⟨x, hx, e, hc, (ptr x).toNat, by omega, by omega, by omega⟩

theorem scc_I1_push {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) (hsp : 0 < sp) {x p : ℕ}
    (hx : stk (sp - 1) = x) (hp : ptr x = p) (hpq : (p : ℤ) < qs (x + 1))
    (hcy : col (et (qa p).toNat) = 0) :
    SccI1 n NE ef et qs qa (fun l => if l = et (qa p).toNat then 1 else col l)
      (fun l => if l = sp then ((et (qa p).toNat : ℕ) : ℤ) else stk l)
      (fun l => if l = et (qa p).toNat then qs (et (qa p).toNat) else
        if l = x then (p + 1 : ℤ) else ptr l) fin i (sp + 1) cnt := by
  set y := et (qa p).toNat with hy
  obtain ⟨x', hxn, e', hcx⟩ := h.stk_ok (sp - 1) (by omega)
  have hxx : x' = x := by rw [hx] at e'; exact_mod_cast e'.symm
  subst hxx
  obtain ⟨hp1, hp2, hp3⟩ := h.ptr_ok x' hxn hcx
  have hmem := scc_csr_mem hq hxn (j := p) (by rw [← hp]; exact hp1) hpq
  have hyn : y < n := het _ hmem.1
  have hyx : y ≠ x' := fun e => by rw [e, hcx] at hcy; norm_num at hcy
  have hE : sccE NE ef et x' y := ⟨_, hmem.1, hmem.2, rfl⟩
  have hm : SccMono col (fun l => if l = y then 1 else col l) := fun z => by
    by_cases hz : z = y
    · subst hz; right; simp [hcy]
    · left; simp [hz]
  have hstk : ∀ q < sp, stk q ≠ y := fun q hq' e => by
    obtain ⟨s, hs, e2, hcs⟩ := h.stk_ok q hq'
    rw [e2] at e; have : s = y := by exact_mod_cast e
    rw [this, hcy] at hcs; norm_num at hcs
  refine ⟨h.i_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.fin_inj, ?_, ?_, scc_mono_key hm h.key⟩
  · intro z hz; by_cases hzy : z = y
    · simp [hzy]
    · simp only [hzy, if_false]; exact h.col3 z hz
  · intro q hq'
    by_cases hqs : q = sp
    · exact ⟨y, hyn, by simp [hqs], by simp⟩
    · obtain ⟨s, hs, e2, hcs⟩ := h.stk_ok q (by omega)
      have hsy : s ≠ y := fun e => hstk q (by omega) (by rw [e2, e])
      exact ⟨s, hs, by simp [hqs, e2], by simp [hsy, hcs]⟩
  · intro q hq' r hr e
    by_cases hqs : q = sp <;> by_cases hrs : r = sp
    · omega
    · simp only [hqs, hrs, if_true, if_false] at e; exact absurd e.symm (hstk r (by omega))
    · simp only [hqs, hrs, if_true, if_false] at e; exact absurd e (hstk q (by omega))
    · simp only [hqs, hrs, if_false] at e; exact h.stk_inj q (by omega) r (by omega) e
  · intro z hz hc1
    by_cases hzy : z = y
    · exact ⟨sp, by omega, by simp [hzy]⟩
    · simp only [hzy, if_false] at hc1
      obtain ⟨q, hq', e⟩ := h.gray_stk z hz hc1
      exact ⟨q, by omega, by simp [show q ≠ sp by omega, e]⟩
  · intro q hq'
    by_cases hqs : q + 1 = sp
    · simp only [show q ≠ sp by omega, if_false, hqs, if_true]
      rw [show q = sp - 1 by omega, hx]; simpa using hE
    · simp only [show q ≠ sp by omega, hqs, if_false]; exact h.chain q (by omega)
  · intro z hz hc1
    by_cases hzy : z = y
    · subst hzy; simp only [if_true]
      exact ⟨le_rfl, scc_qs_mono hq (by omega) (by omega), fun j hj1 hj2 => by omega⟩
    · simp only [hzy, if_false] at hc1 ⊢
      by_cases hzx : z = x'
      · subst hzx; simp only [if_true]
        refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hjp : j = p
        · subst hjp; rw [if_pos hy.symm]; norm_num
        · have := hp3 j hj1 (by omega)
          rw [scc_mono_ne0 hm this]; exact this
      · simp only [hzx, if_false]
        obtain ⟨a1, a2, a3⟩ := h.ptr_ok z hz hc1
        refine ⟨a1, a2, fun j hj1 hj2 => ?_⟩
        have := a3 j hj1 hj2
        rw [scc_mono_ne0 hm this]; exact this
  · intro z hz hc2 e he hef
    have := h.black z hz (scc_mono_2 hm hc2) e he hef
    rw [scc_mono_ne0 hm this]; exact this
  · intro q hq'
    obtain ⟨b, hb, e, hcb⟩ := h.fin_ok q hq'
    exact ⟨b, hb, e, by rw [scc_mono_ne0 hm (by rw [hcb]; norm_num), hcb]⟩
  · intro z hz hc2; exact h.fin_all z hz (scc_mono_2 hm hc2)
  · intro z hz
    have := h.roots z hz
    rw [scc_mono_ne0 hm this]; exact this

theorem scc_I1_skip {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) (hsp : 0 < sp) {x p : ℕ}
    (hx : stk (sp - 1) = x) (hp : ptr x = p) (hpq : (p : ℤ) < qs (x + 1))
    (hcy : col (et (qa p).toNat) ≠ 0) :
    SccI1 n NE ef et qs qa col stk (fun l => if l = x then (p + 1 : ℤ) else ptr l) fin i sp cnt := by
  obtain ⟨x', hxn, e', hcx⟩ := h.stk_ok (sp - 1) (by omega)
  have hxx : x' = x := by rw [hx] at e'; exact_mod_cast e'.symm
  subst hxx
  refine ⟨h.i_le, h.col3, h.stk_ok, h.stk_inj, h.gray_stk, h.chain, ?_, h.black, h.fin_ok,
    h.fin_inj, h.fin_all, h.roots, h.key⟩
  intro z hz hc1
  by_cases hzx : z = x'
  · subst hzx; simp only [if_true]
    obtain ⟨a1, a2, a3⟩ := h.ptr_ok z hz hc1
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    by_cases hjp : j = p
    · subst hjp; exact hcy
    · exact a3 j hj1 (by omega)
  · simp only [hzx, if_false]; exact h.ptr_ok z hz hc1

theorem scc_I1_pop {col stk ptr fin : ℕ → ℤ} {i sp cnt : ℕ}
    (h : SccI1 n NE ef et qs qa col stk ptr fin i sp cnt) (hsp : 0 < sp) {x p : ℕ}
    (hx : stk (sp - 1) = x) (hp : ptr x = p) (hpq : qs (x + 1) ≤ p) :
    SccI1 n NE ef et qs qa (fun l => if l = x then 2 else col l) stk ptr
      (fun l => if l = cnt then (x : ℤ) else fin l) i (sp - 1) (cnt + 1) := by
  obtain ⟨x', hxn, e', hcx⟩ := h.stk_ok (sp - 1) (by omega)
  have hxx : x' = x := by rw [hx] at e'; exact_mod_cast e'.symm
  subst hxx
  obtain ⟨hp1, hp2, hp3⟩ := h.ptr_ok x' hxn hcx
  have hxall : ∀ e < NE, ef e = x' → col (et e) ≠ 0 := by
    intro e he hef
    obtain ⟨j, hj1, hj2, hj3⟩ := scc_csr_cover hq he
    rw [hef] at hj1 hj2
    have := hp3 j hj1 (by omega)
    rwa [hj3] at this
  set col' : ℕ → ℤ := fun l => if l = x' then 2 else col l with hcol'
  have hne : ∀ z, col z ≠ 0 → col' z ≠ 0 := fun z hz => by
    by_cases hzx : z = x' <;> simp [hcol', hzx, hz]
  have hc'x : col' x' = 2 := by simp [hcol']
  have hc'o : ∀ z, z ≠ x' → col' z = col z := fun z hz => by simp [hcol', hz]
  have hstk : ∀ q < sp - 1, stk q ≠ x' := fun q hq' e =>
    absurd (h.stk_inj q (by omega) (sp - 1) (by omega) (by rw [e, hx])) (by omega)
  refine ⟨h.i_le, ?_, ?_, fun q hq' r hr e => h.stk_inj q (by omega) r (by omega) e, ?_,
    fun q hq' => h.chain q (by omega), ?_, ?_, ?_, ?_, ?_, fun z hz => hne z (h.roots z hz), ?_⟩
  · intro z hz; by_cases hzx : z = x'
    · simp [hcol', hzx]
    · rw [hc'o z hzx]; exact h.col3 z hz
  · intro q hq'
    obtain ⟨s, hs, e, hcs⟩ := h.stk_ok q (by omega)
    have hsx : s ≠ x' := fun es => hstk q hq' (by rw [e, es])
    exact ⟨s, hs, e, by rw [hc'o s hsx, hcs]⟩
  · intro z hz hc1
    have hzx : z ≠ x' := fun e => by rw [e, hc'x] at hc1; norm_num at hc1
    rw [hc'o z hzx] at hc1
    obtain ⟨q, hq', e⟩ := h.gray_stk z hz hc1
    have : q ≠ sp - 1 := fun eq => hzx (by rw [eq, hx] at e; exact_mod_cast e.symm)
    exact ⟨q, by omega, e⟩
  · intro z hz hc1
    have hzx : z ≠ x' := fun e => by rw [e, hc'x] at hc1; norm_num at hc1
    rw [hc'o z hzx] at hc1
    obtain ⟨a1, a2, a3⟩ := h.ptr_ok z hz hc1
    exact ⟨a1, a2, fun j hj1 hj2 => hne _ (a3 j hj1 hj2)⟩
  · intro z hz hc2 e he hef
    by_cases hzx : z = x'
    · subst hzx; exact hne _ (hxall e he hef)
    · rw [hc'o z hzx] at hc2; exact hne _ (h.black z hz hc2 e he hef)
  · intro q hq'
    by_cases hqc : q = cnt
    · exact ⟨x', hxn, by simp [hqc], hc'x⟩
    · obtain ⟨b, hb, e, hcb⟩ := h.fin_ok q (by omega)
      have hbx : b ≠ x' := fun eb => by rw [eb, hcx] at hcb; norm_num at hcb
      exact ⟨b, hb, by simp [hqc, e], by rw [hc'o b hbx, hcb]⟩
  · intro q hq' r hr e
    have aux : ∀ q < cnt, fin q ≠ x' := fun q hq' e2 => by
      obtain ⟨b, hb, e3, hcb⟩ := h.fin_ok q hq'
      rw [e3] at e2; have : b = x' := by exact_mod_cast e2
      rw [this, hcx] at hcb; norm_num at hcb
    by_cases hqc : q = cnt <;> by_cases hrc : r = cnt
    · omega
    · simp only [hqc, hrc, if_true, if_false] at e; exact absurd e.symm (aux r (by omega))
    · simp only [hqc, hrc, if_true, if_false] at e; exact absurd e (aux q (by omega))
    · simp only [hqc, hrc, if_false] at e; exact h.fin_inj q (by omega) r (by omega) e
  · intro z hz hc2
    by_cases hzx : z = x'
    · exact ⟨cnt, by omega, by simp [hzx]⟩
    · rw [hc'o z hzx] at hc2
      obtain ⟨q, hq', e⟩ := h.fin_all z hz hc2
      exact ⟨q, by omega, by simp [show q ≠ cnt by omega, e]⟩
  ·
    have gexit : ∀ u v, u < n → col' u = 2 → Relation.ReflTransGen (sccE NE ef et) u v →
        col' v ≠ 2 → ∃ g, Relation.ReflTransGen (sccE NE ef et) u g ∧ col' g = 1 ∧
          Relation.ReflTransGen (sccE NE ef et) g x' := by
      intro u v hu hu2 huv hv2
      obtain ⟨a, b, hua, ha, hab, hb⟩ := scc_exit (fun z => col' z = 2) huv hu2 hv2
      have han : a < n := scc_rtg_lt het hu hua
      obtain ⟨e, he, hef, hetb⟩ := hab
      have hbn : b < n := hetb ▸ het e he
      have hb0 : col b ≠ 0 := by
        by_cases hax : a = x'
        · rw [← hetb]; exact hxall e he (hef.trans hax)
        · rw [← hetb]; rw [hc'o a hax] at ha; exact h.black a han ha e he hef
      have hbx : b ≠ x' := fun eb => hb (by rw [eb]; exact hc'x)
      have hb1 : col b = 1 := by
        rw [hc'o b hbx] at hb
        rcases h.col3 b hbn with h0 | h1 | h2
        · exact absurd h0 hb0
        · exact h1
        · exact absurd h2 hb
      obtain ⟨q, hq', eq⟩ := h.gray_stk b hbn hb1
      have hch := scc_chain stk sp h.chain (sp - 1) (by omega) q (by omega)
      rw [eq, hx] at hch
      simp only [Int.toNat_natCast] at hch
      exact ⟨b, Relation.ReflTransGen.tail hua ⟨e, he, hef, hetb⟩, by rw [hc'o b hbx, hb1], hch⟩
    have posle : ∀ v, v < n → col' v = 2 → ∃ p q, p ≤ q ∧ q < cnt + 1 ∧
        (fun l => if l = cnt then (x' : ℤ) else fin l) p = v ∧
        (fun l => if l = cnt then (x' : ℤ) else fin l) q = x' := by
      intro v hvn hv2
      by_cases hvx : v = x'
      · exact ⟨cnt, cnt, le_rfl, by omega, by simp [hvx], by simp⟩
      · rw [hc'o v hvx] at hv2
        obtain ⟨q0, hq0, e⟩ := h.fin_all v hvn hv2
        exact ⟨q0, cnt, by omega, by omega, by simp [show q0 ≠ cnt by omega, e], by simp⟩
    intro u hu hcu v hv
    by_cases hux : Relation.ReflTransGen (sccE NE ef et) u x' ∧
        Relation.ReflTransGen (sccE NE ef et) x' u
    · by_cases hv2 : col' v = 2
      · exact ⟨x', hux.1, hux.2, Or.inr ⟨hv2, hc'x, posle v (scc_rtg_lt het hu hv) hv2⟩⟩
      · obtain ⟨g, hug, hg1, hgx⟩ := gexit u v hu hcu hv hv2
        exact ⟨g, hug, hgx.trans hux.2, Or.inl hg1⟩
    · have hux' : u ≠ x' := fun e => hux (by subst e; exact ⟨.refl, .refl⟩)
      rw [hc'o u hux'] at hcu
      obtain ⟨w, h1, h2, h3⟩ := h.key u hu hcu v hv
      have hwx : w ≠ x' := fun e => hux (by subst e; exact ⟨h1, h2⟩)
      refine ⟨w, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨hv2, hw2, p, q, hpq', hqc, e1, e2⟩
      · left; rw [hc'o w hwx, h3]
      · have hvx : v ≠ x' := fun e => by rw [e, hcx] at hv2; norm_num at hv2
        right
        exact ⟨by rw [hc'o v hvx, hv2], by rw [hc'o w hwx, hw2], p, q, hpq', by omega,
          by simp [show p ≠ cnt by omega, e1], by simp [show q ≠ cnt by omega, e2]⟩

end Steps
end Phase1

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def sccW1 (qs col ptr : ℕ → ℤ) (x : ℕ) : ℕ :=
  if col x = 0 then 2 + sccDeg qs x else if col x = 1 then 1 + (qs (x + 1) - ptr x).toNat else 0

def sccPhi1 (n : ℕ) (qs col ptr : ℕ → ℤ) (i : ℕ) : ℕ :=
  (n - i) + ∑ x ∈ Finset.range n, sccW1 qs col ptr x

section Pot

variable {n : ℕ} {qs : ℕ → ℤ}

theorem scc_phi1_pushroot {col ptr : ℕ → ℤ} {i : ℕ} (hi : i < n) (hc : col i = 0) :
    sccPhi1 n qs (fun l => if l = i then 1 else col l) (fun l => if l = i then qs i else ptr l)
      (i + 1) + 1 ≤ sccPhi1 n qs col ptr i := by
  unfold sccPhi1
  have := scc_sum_upd n i (sccW1 qs col ptr)
    (sccW1 qs (fun l => if l = i then 1 else col l) (fun l => if l = i then qs i else ptr l)) hi
    (fun z hz => by simp [sccW1, hz])
  have h1 : sccW1 qs col ptr i = 2 + sccDeg qs i := by simp [sccW1, hc]
  have h2 : sccW1 qs (fun l => if l = i then 1 else col l) (fun l => if l = i then qs i else ptr l) i
      = 1 + sccDeg qs i := by simp [sccW1, sccDeg]
  omega

theorem scc_phi1_skiproot {col ptr : ℕ → ℤ} {i : ℕ} (hi : i < n) :
    sccPhi1 n qs col ptr (i + 1) + 1 ≤ sccPhi1 n qs col ptr i := by
  unfold sccPhi1; omega

theorem scc_phi1_push {col ptr : ℕ → ℤ} {i x y p : ℕ} (hx : x < n) (hy : y < n) (hxy : y ≠ x)
    (hcx : col x = 1) (hcy : col y = 0) (hp : ptr x = p) (hpq : (p : ℤ) < qs (x + 1)) :
    sccPhi1 n qs (fun l => if l = y then 1 else col l)
      (fun l => if l = y then qs y else if l = x then (p + 1 : ℤ) else ptr l) i + 1 ≤
      sccPhi1 n qs col ptr i := by
  unfold sccPhi1
  set ptr' : ℕ → ℤ := fun l => if l = y then qs y else if l = x then (p + 1 : ℤ) else ptr l
  have e1 := scc_sum_upd n x (sccW1 qs col ptr) (sccW1 qs col ptr') hx (fun z hz => by
    by_cases hzy : z = y
    · subst hzy; simp [sccW1, hcy]
    · simp [sccW1, ptr', hz, hzy])
  have e2 := scc_sum_upd n y (sccW1 qs col ptr') (sccW1 qs (fun l => if l = y then 1 else col l) ptr')
    hy (fun z hz => by simp [sccW1, hz])
  have h1 : sccW1 qs col ptr x = 1 + (qs (x + 1) - p).toNat := by simp [sccW1, hcx, hp]
  have h2 : sccW1 qs col ptr' x = 1 + (qs (x + 1) - (p + 1)).toNat := by
    simp [sccW1, hcx, ptr', hxy.symm]
  have h3 : sccW1 qs col ptr' y = 2 + sccDeg qs y := by simp [sccW1, hcy]
  have h4 : sccW1 qs (fun l => if l = y then 1 else col l) ptr' y = 1 + sccDeg qs y := by
    simp [sccW1, ptr', sccDeg]
  have h5 : (qs (x + 1) - p).toNat = (qs (x + 1) - (p + 1)).toNat + 1 := by omega
  omega

theorem scc_phi1_skip {col ptr : ℕ → ℤ} {i x p : ℕ} (hx : x < n)
    (hcx : col x = 1) (hp : ptr x = p) (hpq : (p : ℤ) < qs (x + 1)) :
    sccPhi1 n qs col (fun l => if l = x then (p + 1 : ℤ) else ptr l) i + 1 ≤
      sccPhi1 n qs col ptr i := by
  unfold sccPhi1
  have e1 := scc_sum_upd n x (sccW1 qs col ptr)
    (sccW1 qs col (fun l => if l = x then (p + 1 : ℤ) else ptr l)) hx (fun z hz => by
    simp [sccW1, hz])
  have h1 : sccW1 qs col ptr x = 1 + (qs (x + 1) - p).toNat := by simp [sccW1, hcx, hp]
  have h2 : sccW1 qs col (fun l => if l = x then (p + 1 : ℤ) else ptr l) x =
      1 + (qs (x + 1) - (p + 1)).toNat := by simp [sccW1, hcx]
  have h5 : (qs (x + 1) - p).toNat = (qs (x + 1) - (p + 1)).toNat + 1 := by omega
  omega

theorem scc_phi1_pop {col ptr : ℕ → ℤ} {i x p : ℕ} (hx : x < n)
    (hcx : col x = 1) (hp : ptr x = p) (hpq : qs (x + 1) ≤ p) :
    sccPhi1 n qs (fun l => if l = x then 2 else col l) ptr i + 1 ≤ sccPhi1 n qs col ptr i := by
  unfold sccPhi1
  have e1 := scc_sum_upd n x (sccW1 qs col ptr) (sccW1 qs (fun l => if l = x then 2 else col l) ptr)
    hx (fun z hz => by simp [sccW1, hz])
  have h1 : sccW1 qs col ptr x = 1 := by simp [sccW1, hcx, hp]; omega
  have h2 : sccW1 qs (fun l => if l = x then 2 else col l) ptr x = 0 := by simp [sccW1]
  omega

end Pot

structure SccCtx (K n NE : ℕ) (ef et : ℕ → ℕ) (A0 : ISt) : Prop where
  vn : A0.v vN = n
  vone : A0.v vONE = 1
  room : Room K (4 * (n + NE) + 8)
  ef_eq : ∀ i < NE, A0.a aEF i = ef i
  et_eq : ∀ i < NE, A0.a aET i = et i
  ef_lt : ∀ i < NE, ef i < n
  et_lt : ∀ i < NE, et i < n
  out : SccCSR n NE ef (A0.a aQS) (A0.a aQA)
  inn : SccCSR n NE et (A0.a aRS) (A0.a aRA)

theorem scc_frm_in {A0 A : ISt} (h : sccFrm A0 A) (t : Fin NA) (ht : 26 ≤ t.val ∨ t.val < 21) (l : ℕ) :
    A.a t l = A0.a t l := by
  refine h.2.2 t l ?_ ?_ ?_ ?_ ?_ <;> rintro rfl <;> revert ht <;> decide

theorem scc_frm_v {A0 A : ISt} (h : sccFrm A0 A) (z : Fin NV) (hz : 20 ≤ z.val) : A.v z = A0.v z :=
  h.2.1 z (Or.inr hz)

def SccInv1 (n NE : ℕ) (ef et : ℕ → ℕ) (A0 A : ISt) : Prop :=
  ∃ i sp cnt : ℕ, A.v sccI = i ∧ A.v sccSP = sp ∧ A.v sccCNT = cnt ∧ A.v sccC = (i : ℤ) - n - sp ∧
    sccFrm A0 A ∧
    SccI1 n NE ef et (A0.a aQS) (A0.a aQA) (A.a aCol) (A.a aStk) (A.a aPtr) (A.a aFin) i sp cnt

def sccMu1 (n : ℕ) (A0 A : ISt) : ℕ :=
  800 * sccPhi1 n (A0.a aQS) (A.a aCol) (A.a aPtr) (A.v sccI).toNat

section Loop1

variable {K n NE : ℕ} {ef et : ℕ → ℕ} {A0 : ISt}

theorem scc_step1 (A : ISt) {i i' sp' cnt' : ℕ} {fc fs fp ff : ℕ → ℤ}
    (hAi : A.v sccI = i) (hfr : sccFrm A0 A)
    (hw : wp K sccBody1 (fun B => sccPost1 n A B i' sp' cnt' fc fs fp ff) A)
    (hI : SccI1 n NE ef et (A0.a aQS) (A0.a aQA) fc fs fp ff i' sp' cnt')
    (hphi : sccPhi1 n (A0.a aQS) fc fp i' + 1 ≤ sccPhi1 n (A0.a aQS) (A.a aCol) (A.a aPtr) i) :
    IRuns K sccBody1 A 400 (fun B => SccInv1 n NE ef et A0 B ∧
      sccMu1 n A0 B + 400 + 5 ≤ sccMu1 n A0 A) := by
  refine (wp_ok _ _ _ hw).mono scc_wcost1 (fun B hB => ?_)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hB
  have e6 : B.a aCol = fc := funext b6
  have e7 : B.a aStk = fs := funext b7
  have e8 : B.a aPtr = fp := funext b8
  have e9 : B.a aFin = ff := funext b9
  refine ⟨⟨i', sp', cnt', b1, b2, b3, b4, scc_frm_trans hfr b5, ?_⟩, ?_⟩
  · rw [e6, e7, e8, e9]; exact hI
  · unfold sccMu1; rw [b1, hAi, e6, e8]; simp only [Int.toNat_natCast]; omega

theorem scc_loop1 (hc : SccCtx K n NE ef et A0) :
    ∀ A, SccInv1 n NE ef et A0 A → IRuns K (.loop sccC sccBody1) A (sccMu1 n A0 A + 5)
      (fun B => SccInv1 n NE ef et A0 B ∧ ¬ B.v sccC < 0) := by
  refine iloop_pot sccC sccBody1 (SccInv1 n NE ef et A0) (sccMu1 n A0) ?_
  intro A hInv hneg
  obtain ⟨i, sp, cnt, hi, hsp, hcnt, hC, hfr, hI⟩ := hInv
  refine ⟨400, ?_⟩
  have hR := hc.room
  unfold Room at hR
  have hn : A.v vN = n := by rw [scc_frm_v hfr vN (by decide), hc.vn]
  have hone : A.v vONE = 1 := by rw [scc_frm_v hfr vONE (by decide), hc.vone]
  have qsA : ∀ l, A.a aQS l = A0.a aQS l := scc_frm_in hfr aQS (by decide)
  have qaA : ∀ l, A.a aQA l = A0.a aQA l := scc_frm_in hfr aQA (by decide)
  have etA : ∀ l, A.a aET l = A0.a aET l := scc_frm_in hfr aET (by decide)
  have hspn := scc_I1_sp_le hI
  have hcntn := scc_I1_cnt_le hI
  have hNE : ∀ c ≤ n, 0 ≤ A0.a aQS c ∧ A0.a aQS c ≤ NE := fun c hc' =>
    ⟨scc_qs_nonneg hc.out hc', scc_qs_le hc.out hc'⟩
  rcases Nat.eq_zero_or_pos sp with hsp0 | hsp0
  · subst hsp0
    have hsp' : A.v sccSP = 0 := by simpa using hsp
    have hin : i < n := by rw [hC] at hneg; push_cast at hneg; omega
    rcases hI.col3 i hin with h0 | h1 | h2
    · have hq := hNE i hin.le
      have hw := scc_b1_pushroot K (4 * (n + NE) + 8) n A i cnt (A0.a aQS i).toNat hR (by omega)
        (by omega) hi hsp' hcnt hn hone hin h0 (by rw [qsA]; omega)
      rw [Int.toNat_of_nonneg hq.1] at hw
      exact scc_step1 A hi hfr hw (scc_I1_pushroot hc.out hc.et_lt hI hin h0)
        (scc_phi1_pushroot hin h0)
    · exact scc_step1 A hi hfr
        (scc_b1_skiproot K (4 * (n + NE) + 8) n A i cnt _ hR (by omega) hi hsp' hcnt hn hone hin
          rfl (by omega) (by omega))
        (scc_I1_skiproot hc.out hc.et_lt hI hin (by omega)) (scc_phi1_skiproot hin)
    · exact scc_step1 A hi hfr
        (scc_b1_skiproot K (4 * (n + NE) + 8) n A i cnt _ hR (by omega) hi hsp' hcnt hn hone hin
          rfl (by omega) (by omega))
        (scc_I1_skiproot hc.out hc.et_lt hI hin (by omega)) (scc_phi1_skiproot hin)
  · obtain ⟨x, hxn, hx, hcx, p, hp, hp1, hp2⟩ := scc_I1_top hc.out hc.et_lt hI hsp0
    have hin : i ≤ n := hI.i_le
    have hq1 := hNE (x + 1) (by omega)
    by_cases hpq : (p : ℤ) < A0.a aQS (x + 1)
    · have hmem := scc_csr_mem hc.out hxn (j := p) (by omega) hpq
      have hyn := hc.et_lt _ hmem.1
      have hqaM : A0.a aQA p ≤ ((4 * (n + NE) + 8 : ℕ) : ℤ) := by
        have := hmem.1; push_cast; omega
      have hy : A.a aET (A0.a aQA p).toNat = ((et (A0.a aQA p).toNat : ℕ) : ℤ) := by
        rw [etA, hc.et_eq _ hmem.1]
      rcases hI.col3 _ hyn with h0 | h1 | h2
      · have hqy := hNE (et (A0.a aQA p).toNat) hyn.le
        have hw := scc_b1_push K (4 * (n + NE) + 8) n A i sp cnt x p (A0.a aQS (x + 1)).toNat
          (et (A0.a aQA p).toNat) (A0.a aQS (et (A0.a aQA p).toNat)).toNat (A0.a aQA p) hR
          (by omega) (by omega) (by omega) hqaM hi hsp hcnt hn hone hin hspn hsp0 hx hxn hp
          (by rw [qsA]; omega) (by omega) (qaA p) hy hyn h0 (by rw [qsA]; omega)
        rw [Int.toNat_of_nonneg hqy.1] at hw
        have hyx : et (A0.a aQA p).toNat ≠ x := fun e => by rw [e, hcx] at h0; norm_num at h0
        exact scc_step1 A hi hfr hw (scc_I1_push hc.out hc.et_lt hI hsp0 hx hp hpq h0)
          (scc_phi1_push hxn hyn hyx hcx h0 hp hpq)
      · exact scc_step1 A hi hfr
          (scc_b1_skip K (4 * (n + NE) + 8) n A i sp cnt x p (A0.a aQS (x + 1)).toNat
            (et (A0.a aQA p).toNat) (A0.a aQA p) _ hR (by omega) (by omega) hqaM hi hsp hcnt hn
            hone hin hspn hsp0 hx hxn hp (by rw [qsA]; omega) (by omega) (qaA p) hy hyn rfl
            (by omega) (by omega))
          (scc_I1_skip hc.out hc.et_lt hI hsp0 hx hp hpq (by omega))
          (scc_phi1_skip hxn hcx hp hpq)
      · exact scc_step1 A hi hfr
          (scc_b1_skip K (4 * (n + NE) + 8) n A i sp cnt x p (A0.a aQS (x + 1)).toNat
            (et (A0.a aQA p).toNat) (A0.a aQA p) _ hR (by omega) (by omega) hqaM hi hsp hcnt hn
            hone hin hspn hsp0 hx hxn hp (by rw [qsA]; omega) (by omega) (qaA p) hy hyn rfl
            (by omega) (by omega))
          (scc_I1_skip hc.out hc.et_lt hI hsp0 hx hp hpq (by omega))
          (scc_phi1_skip hxn hcx hp hpq)
    · have hpq' : A0.a aQS (x + 1) ≤ p := by omega
      exact scc_step1 A hi hfr
        (scc_b1_pop K (4 * (n + NE) + 8) n A i sp cnt x p (A0.a aQS (x + 1)).toNat hR (by omega)
          (by omega) (by omega) hi hsp hcnt hn hone hin hspn hsp0 hx hxn hp (by rw [qsA]; omega)
          (by omega))
        (scc_I1_pop hc.out hc.et_lt hI hsp0 hx hp hpq') (scc_phi1_pop hxn hcx hp hpq')

end Loop1

end ChenCapacityTerminals.Exact.HV

end


