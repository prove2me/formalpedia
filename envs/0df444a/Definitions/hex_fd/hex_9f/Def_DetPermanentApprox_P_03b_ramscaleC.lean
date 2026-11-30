-- Prove2me | Definitions.hex_fd.hex_9f.Def_DetPermanentApprox_P_03b_ramscaleC
-- name    : DetPermanentApprox_P_03b_ramscaleC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:34:49.494894+00:00
-- url     : https://prove2.me/theorems/fd9f4681-28dc-4cb2-8026-9c2c79b3b450
-- title:
--   Phase A on the real RAM, part 3: final scalings, rounding, top-level specification and bit lengths
-- statement:
--   The final Bellman–Ford pass, the scalings $X,Y$, the precision $p$, the rounded matrix $C$ and the product $S=\prod X\prod Y$ on the real RAM; the top-level specification of the phase A program (cost $O(n^6+n^2E)$), and bit-length bounds for every value it writes on rational inputs.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Mathlib
import Definitions.hex_91.hex_a7.Def_DetPermanentApprox_RAM_Bits
import Definitions.hex_b7.hex_f5.Def_DetPermanentApprox_P_03a_ramscaleB
import Definitions.hex_cf.hex_90.Def_DetPermanentApprox_P_03c_ramscaleCeil

-- ===== Sol_RAMSCALE_fin =====
section

/-!
RAMSCALE: the scalings `X i = d(row i)`, `Y j = 1 / d(col j)`, and the precision `p` with `2^p`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-! ### X and Y -/

def xyBody : Stmt :=
  seqs [loadArr T6 kD PV, storeArr kX PV T6, op (.pcopy W PV), op (.pcopy CW PN), incLoop W CW,
    loadArr T6 kD W, safeInv T7 T6, storeArr kY PV T7]

theorem xyBody_spec {n : ℕ} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hD : RepV kD d σ)
    {j : ℕ} (hj : j < n) (hV : σ.ptrs PV = j) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h0 : okR 0)
    (h2 : okR (d (.inr ⟨j, hj⟩) * d (.inr ⟨j, hj⟩))) (hinv : okR (1 / d (.inr ⟨j, hj⟩))) :
    ∃ σ', Runs okR okP xyBody σ σ' (400 * n + 50) ∧ Fr [T6, T7, T5] [Q1, C1, W, CW] [kX, kY] σ σ' ∧
      arr σ' kX j = d (.inl ⟨j, hj⟩) ∧ arr σ' kY j = 1 / d (.inr ⟨j, hj⟩) ∧
      (∀ e, e ≠ j → arr σ' kX e = arr σ kX e ∧ arr σ' kY e = arr σ kY e) := by
  obtain ⟨σ1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := PV)
    (by decide) hV hctx.1 hP (by nlinarith)
  have hT6 : σ1.regs T6 = d (.inl ⟨j, hj⟩) := by rw [e1]; exact hD (.inl ⟨j, hj⟩)
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kX) (e := PV) (r := T6)
    (by decide) (σ := σ1) (by rw [f1.ptrs _ (by decide)]; exact hV) hctx1.1 hP (by nlinarith)
  have f12 := f1.trans f2
  have hctx2 := hctx.of_fr f12 (by decide) (by decide)
  have r3 := Runs.pcopy (okR := okR) (okP := okP) (q := W) (q' := PV) (σ := σ2)
  set σ3 : St := ⟨σ2.regs, update σ2.ptrs W (σ2.ptrs PV), σ2.mem⟩
  have r4 := Runs.pcopy (okR := okR) (okP := okP) (q := CW) (q' := PN) (σ := σ3)
  set σ4 : St := ⟨σ3.regs, update σ3.ptrs CW (σ3.ptrs PN), σ3.mem⟩
  have hW4 : σ4.ptrs W = j := by simp [σ4, σ3, f12.ptrs PV (by decide), hV]
  have hCW4 : σ4.ptrs CW = n := by
    simp [σ4, σ3, update_of_ne (show PN ≠ W by decide), f12.ptrs PN (by decide), hctx.2.2.1]
  have hZ4 : σ4.ptrs Z = 0 := by
    simp [σ4, σ3, update_of_ne (show Z ≠ W by decide), update_of_ne (show Z ≠ CW by decide), hctx2.1]
  have r5 := incLoop_spec (okR := okR) (okP := okP) (q := W) (c := CW) (by decide) (by decide)
    (by decide) hCW4 hZ4 (fun m hm => ⟨okP_of hP (by rw [hW4]; omega) (by rw [hW4]; push_cast; nlinarith),
      okP_of hP (by push_cast; nlinarith) (by push_cast; nlinarith)⟩)
  set σ5 : St := ⟨σ4.regs, update (update σ4.ptrs W (σ4.ptrs W + n)) CW 0, σ4.mem⟩
  have f5 : Fr [] [W, CW] [] σ2 σ5 :=
    ((((Fr.setPtr σ2 W _).trans (Fr.setPtr σ3 CW _)).trans (Fr.setPtr σ4 W _)).trans
      (Fr.setPtr ⟨σ4.regs, update σ4.ptrs W (σ4.ptrs W + n), σ4.mem⟩ CW 0)).mono
      (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  have f15 := f12.trans f5
  have hctx5 := hctx.of_fr f15 (by decide) (by decide)
  have hW5 : σ5.ptrs W = n + j := by simp [σ5, hW4]; ring
  obtain ⟨σ6, r6, f6, e6⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := W)
    (by decide) hW5 hctx5.1 hP (by nlinarith)
  have hT6' : σ6.regs T6 = d (.inr ⟨j, hj⟩) := by
    rw [e6, f15.arr (by decide) (by simp <;> decide)]; exact hD (.inr ⟨j, hj⟩)
  have hctx6 := hctx5.of_fr f6 (by decide) (by decide)
  obtain ⟨σ7, r7, f7, e7⟩ := safeInv_spec (okR := okR) (okP := okP) (d := T7) (x := T6)
    (by decide) (by decide) (σ := σ6) hctx6.2.1 (by decide) h0 (by rw [hT6']; exact h2)
    (by rw [hT6']; exact hinv)
  have f17 := (f15.trans f6).trans f7
  have hctx7 := hctx.of_fr f17 (by decide) (by decide)
  obtain ⟨σ8, r8, f8, e8⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kY) (e := PV) (r := T7)
    (by decide) (σ := σ7) (by rw [f17.ptrs _ (by decide)]; exact hV) hctx7.1 hP (by nlinarith)
  refine ⟨σ8, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 (Runs.seqs_cons r6 (Runs.seqs_cons r7 (Runs.seqs_cons r8
    Runs.seqs_nil)))))))).mono (by nlinarith), (f17.trans f8).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    ?_, ?_, fun e he => ⟨?_, ?_⟩⟩
  · rw [show arr σ8 kX j = arr σ7 kX j from (f8.arr (by decide) (by simp <;> decide) j),
      show arr σ7 kX j = arr σ2 kX j from ((f5.trans f6).trans f7).arr (by decide) (by simp) j]
    show σ2.mem _ = _; rw [e2, update_self, hT6]
  · show σ8.mem _ = _; rw [e8, update_self, e7, hT6']
  · rw [show arr σ8 kX e = arr σ7 kX e from (f8.arr (by decide) (by simp <;> decide) e),
      show arr σ7 kX e = arr σ2 kX e from ((f5.trans f6).trans f7).arr (by decide) (by simp) e]
    show σ2.mem _ = _; rw [e2, arr_upd _ _ _ _ _ _ (by decide) (by decide), if_neg (by omega)]
    exact f1.arr (by decide) (by simp <;> decide) e
  · show σ8.mem _ = _; rw [e8, arr_upd _ _ _ _ _ _ (by decide) (by decide), if_neg (by omega)]
    exact f17.arr (by decide) (by simp <;> decide) e


def xyLoop : Stmt := seq (op (.pset PV 0)) (forUp PV PN xyBody)

theorem xyLoop_spec {n : ℕ} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hD : RepV kD d σ)
    {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h0 : okR 0)
    (h2 : ∀ j : Fin n, okR (d (.inr j) * d (.inr j))) (hinv : ∀ j : Fin n, okR (1 / d (.inr j))) :
    ∃ σ', Runs okR okP xyLoop σ σ' (n * (400 * n + 53) + 2) ∧
      Fr [T6, T7, T5] [Q1, C1, W, CW, PV] [kX, kY] σ σ' ∧
      (∀ i : Fin n, arr σ' kX i = d (.inl i)) ∧ (∀ j : Fin n, arr σ' kY j = 1 / d (.inr j)) := by
  have h0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr [T6, T7, T5] [Q1, C1, W, CW, PV] [kX, kY] σ x ∧
    ∀ i : Fin n, (i : ℕ) < j → arr x kX i = d (.inl i) ∧ arr x kY i = 1 / d (.inr i)
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := PN) (body := xyBody) 0 n (400 * n + 50) J
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1, e2, e3⟩ := xyBody_spec (okR := okR) (okP := okP) hc
        (hD.of_fr hf (by decide) (by simp <;> decide)) hj (by simpa using hxi) hP hPB h0
        (h2 ⟨j, hj⟩) (hinv ⟨j, hj⟩)
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      have fS := Fr.setPtr x1 PV ((0:ℤ) + j + 1)
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr fS (by decide) (by decide),
        ((hf.trans f1).trans fS).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun i hi => ?_⟩
      show x1.mem _ = _ ∧ x1.mem _ = _
      by_cases hij : (i : ℕ) = j
      · have : i = ⟨j, hj⟩ := Fin.ext hij
        subst this; exact ⟨e1, e2⟩
      · obtain ⟨a, b⟩ := e3 i hij
        obtain ⟨a', b'⟩ := he i (by omega)
        exact ⟨a.trans a', b.trans b'⟩)
    σ0 ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩ (by simp [σ0])
    (by simp [σ0, update_of_ne (show PN ≠ PV by decide), hctx.2.2.1])
  exact ⟨y, (Runs.seq h0' hy).mono (by nlinarith), fy, fun i => (ey i i.2).1, fun j => (ey j j.2).2⟩

/-! ### Precision `p = clog 2 (n · n!) + s` and `2^p` -/

abbrev FAC : ℕ := 260
abbrev KR : ℕ := 261
abbrev PW : ℕ := 262
abbrev CR : ℕ := 263
abbrev PREG : ℕ := 264
abbrev POW : ℕ := 265
abbrev DF2 : ℕ := 266
abbrev TS : ℕ := 267
abbrev KI : ℕ := 246

def factLoop : Stmt :=
  seqs [op (.const FAC 1), op (.const KR 0), op (.pset KI 0),
    forUp KI PN (seq (op (.add KR KR ONE)) (op (.mul FAC FAC KR)))]

theorem factLoop_spec {n : ℕ} (hn : 1 ≤ n) {σ : St} (hctx : Ctx n σ) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hnat : ∀ m : ℕ, m ≤ n.factorial * n → okR (m : ℝ)) :
    ∃ σ', Runs okR okP factLoop σ σ' (5 * n + 4) ∧ Fr [FAC, KR] [KI] [] σ σ' ∧
      σ'.regs FAC = (n.factorial : ℝ) ∧ σ'.regs KR = (n : ℝ) := by
  have hfn : ∀ k ≤ n, k.factorial ≤ n.factorial * n ∧ k ≤ n.factorial * n := by
    intro k hk
    have h1 := Nat.factorial_le hk
    have := Nat.self_le_factorial n
    constructor <;> nlinarith [Nat.factorial_pos n]
  have r1 := Runs.const (okR := okR) (okP := okP) (d := FAC) (c := 1) (σ := σ)
    (by simpa using hnat 1 (by have := hfn 0 (Nat.zero_le _); simpa using this.1))
  have r2 := Runs.const (okR := okR) (okP := okP) (d := KR) (c := 0)
    (σ := ⟨update σ.regs FAC 1, σ.ptrs, σ.mem⟩) (by simpa using hnat 0 (Nat.zero_le _))
  have r3 := Runs.pset0 (okR := okR) (okP := okP) (i := KI)
    (σ := ⟨update (update σ.regs FAC 1) KR 0, σ.ptrs, σ.mem⟩) (okP_of hP (by omega) (by omega))
  set σ3 : St := ⟨update (update σ.regs FAC 1) KR 0, update σ.ptrs KI 0, σ.mem⟩
  let J : ℕ → St → Prop := fun j x => x.regs FAC = (j.factorial : ℝ) ∧ x.regs KR = (j : ℝ) ∧
    Fr [FAC, KR] [KI] [] σ x
  obtain ⟨y, hy, ⟨e1, e2, fy⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := KI)
    (hi := PN) (body := seq (op (.add KR KR ONE)) (op (.mul FAC FAC KR))) 0 n 2 J
    (by
      intro j hj x ⟨h1, h2, hf⟩ hxi hxh
      have hone : x.regs ONE = 1 := by rw [hf.regs _ (by decide)]; exact hctx.2.1
      have ra := Runs.add (okR := okR) (okP := okP) (d := KR) (i := KR) (j := ONE) (σ := x) (by
        rw [h2, hone]; exact_mod_cast hnat (j + 1) (hfn (j + 1) hj).2)
      set xa : St := ⟨update x.regs KR (x.regs KR + x.regs ONE), x.ptrs, x.mem⟩
      have rb := Runs.mul (okR := okR) (okP := okP) (d := FAC) (i := FAC) (j := KR) (σ := xa) (by
        simp only [xa, update_self, update_of_ne (show FAC ≠ KR by decide), h1, h2, hone]
        have hh := hnat ((j + 1).factorial) (hfn (j + 1) hj).1
        rw [Nat.factorial_succ] at hh; push_cast at hh; convert hh using 1; ring)
      refine ⟨_, Runs.seq ra rb, by simpa using hxi, by simpa using hxh,
        okP_of hP (by omega) (by push_cast; nlinarith), ?_, ?_, ?_⟩
      · simp [xa, h1, h2, hone, Nat.factorial_succ]; ring
      · simp [xa, h2, hone]
      · exact ((hf.trans (Fr.setReg x KR _)).trans (Fr.setReg xa FAC _)).trans (Fr.setPtr _ KI _)
          |>.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))))
    σ3 ⟨by simp [σ3], by simp [σ3], (((Fr.setReg σ FAC 1).trans (Fr.setReg _ KR 0)).trans
      (Fr.setPtr ⟨update (update σ.regs FAC 1) KR 0, σ.ptrs, σ.mem⟩ KI 0)).mono
        (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))⟩
    (by simp [σ3]) (by simp [σ3, update_of_ne (show PN ≠ KI by decide), hctx.2.2.1])
  exact ⟨y, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons hy
    Runs.seqs_nil)))).mono (by nlinarith), fy, e1, e2⟩


def clogBody : Stmt := seqs [op (.add PW PW PW), op (.add CR CR ONE), op (.sub DF2 FAC PW)]

def clogLoop : Stmt :=
  seqs [op (.const PW 1), op (.const CR 0), op (.sub DF2 FAC PW), whileGt DF2 clogBody]

theorem clogLoop_spec {σ : St} (hone : σ.regs ONE = 1) {F : ℕ} (hF : σ.regs FAC = F)
    (hok : ∀ j ≤ Nat.clog 2 F, okR ((2 : ℝ) ^ j) ∧ okR (j : ℝ) ∧ okR ((F : ℝ) - 2 ^ j)) :
    ∃ σ', Runs okR okP clogLoop σ σ' (5 * Nat.clog 2 F + 4) ∧ Fr [PW, CR, DF2] [] [] σ σ' ∧
      σ'.regs PW = 2 ^ Nat.clog 2 F ∧ σ'.regs CR = (Nat.clog 2 F : ℝ) := by
  set c := Nat.clog 2 F with hc
  have r1 := Runs.const (okR := okR) (okP := okP) (d := PW) (c := 1) (σ := σ)
    (by simpa using (hok 0 (Nat.zero_le _)).1)
  have r2 := Runs.const (okR := okR) (okP := okP) (d := CR) (c := 0)
    (σ := ⟨update σ.regs PW 1, σ.ptrs, σ.mem⟩) (by simpa using (hok 0 (Nat.zero_le _)).2.1)
  have r3 := Runs.sub (okR := okR) (okP := okP) (d := DF2) (i := FAC) (j := PW)
    (σ := ⟨update (update σ.regs PW 1) CR 0, σ.ptrs, σ.mem⟩)
    (by simpa [hF] using (hok 0 (Nat.zero_le _)).2.2)
  let x : ℕ → St := fun j =>
    ⟨update (update (update σ.regs PW (2 ^ j)) CR (j : ℝ)) DF2 ((F : ℝ) - 2 ^ j), σ.ptrs, σ.mem⟩
  have hx0 : (⟨update (update (update σ.regs PW 1) CR 0) DF2
      ((update (update σ.regs PW 1) CR 0) FAC - (update (update σ.regs PW 1) CR 0) PW),
      σ.ptrs, σ.mem⟩ : St) = x 0 := by simp [x, hF]
  have xONE : ∀ j, (x j).regs ONE = 1 := fun j => by
    simp only [x]; rw [update_of_ne (by decide), update_of_ne (by decide), update_of_ne (by decide)]
    exact hone
  have xFAC : ∀ j, (x j).regs FAC = F := fun j => by simp [x, hF]
  have r4 := Runs.whileGt_family (okR := okR) (okP := okP) (r := DF2) (body := clogBody) c 3 x
    (fun j hj => ⟨by
      have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).1 hj
      simp [x]; exact_mod_cast this, by
      have ra := Runs.add (okR := okR) (okP := okP) (d := PW) (i := PW) (j := PW) (σ := x j) (by
        simp [x]; rw [← two_mul, ← pow_succ']; exact (hok (j + 1) (by omega)).1)
      set xa : St := ⟨update (x j).regs PW ((x j).regs PW + (x j).regs PW), (x j).ptrs, (x j).mem⟩
      have xaONE : xa.regs ONE = 1 := by
        simp only [xa]; rw [update_of_ne (by decide)]; exact xONE j
      have xaCR : xa.regs CR = j := by simp [xa, x]
      have rb := Runs.add (okR := okR) (okP := okP) (d := CR) (i := CR) (j := ONE) (σ := xa) (by
        rw [xaONE, xaCR]; exact_mod_cast (hok (j + 1) (by omega)).2.1)
      set xb : St := ⟨update xa.regs CR (xa.regs CR + xa.regs ONE), xa.ptrs, xa.mem⟩
      have xbreg : xb.regs = update xa.regs CR ((j : ℝ) + 1) := by simp only [xb, xaONE, xaCR]
      have xareg : xa.regs = update (x j).regs PW (2 ^ (j + 1)) := by
        simp only [xa]; congr 1; simp [x]; ring
      have rc := Runs.sub (okR := okR) (okP := okP) (d := DF2) (i := FAC) (j := PW) (σ := xb) (by
        simp [xb, xa, x, hF]; rw [← two_mul, ← pow_succ']; exact (hok (j + 1) (by omega)).2.2)
      refine (Runs.seqs_cons ra (Runs.seqs_cons rb (Runs.seqs_cons rc Runs.seqs_nil))).of_eq ?_
        |>.mono (by omega)
      show (⟨update xb.regs DF2 (xb.regs FAC - xb.regs PW), _, _⟩ : St) = _
      rw [xbreg, xareg]; simp only [x]; congr 1; funext r; simp only [update_apply]
      split_ifs <;> simp_all⟩)
    (by
      have := Nat.le_pow_clog (b := 2) (by norm_num) F
      simp [x]; rw [← hc] at this; exact_mod_cast this)
  refine ⟨x c, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons (r3.of_eq hx0)
    (Runs.seqs_cons r4 Runs.seqs_nil)))).mono (by nlinarith),
    ⟨fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, by simp [x], by simp [x]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [x, update_of_ne hr.1, update_of_ne hr.2.1, update_of_ne hr.2.2]

noncomputable def precCode (s : ℕ) : Stmt :=
  seqs [factLoop, op (.mul FAC FAC KR), clogLoop, op (.const TS (s : ℝ)), op (.add PREG CR TS),
    op (.const TS ((2 : ℝ) ^ s)), op (.mul POW PW TS)]

/-- Value hypotheses of the precision computation. -/
structure PrecOK (okR : ℝ → Prop) (n s : ℕ) : Prop where
  nat : ∀ m : ℕ, m ≤ n.factorial * n → okR (m : ℝ)
  clog : ∀ j ≤ Nat.clog 2 (n * n.factorial),
    okR ((2 : ℝ) ^ j) ∧ okR (j : ℝ) ∧ okR (((n * n.factorial : ℕ) : ℝ) - 2 ^ j)
  sv : okR (s : ℝ)
  p : okR (precision n s : ℝ)
  twos : okR ((2 : ℝ) ^ s)
  pow : okR ((2 : ℝ) ^ precision n s)

def precCost (n : ℕ) : ℕ := 5 * n + 5 * Nat.clog 2 (n * n.factorial) + 20

theorem precCode_spec (s : ℕ) {n : ℕ} (hn : 1 ≤ n) {σ : St} (hctx : Ctx n σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : PrecOK okR n s) :
    ∃ σ', Runs okR okP (precCode s) σ σ' (precCost n) ∧
      Fr [FAC, KR, PW, CR, DF2, TS, PREG, POW] [KI] [] σ σ' ∧
      σ'.regs PREG = (precision n s : ℝ) ∧ σ'.regs POW = 2 ^ precision n s := by
  obtain ⟨σ1, r1, f1, e1, e2⟩ := factLoop_spec (okR := okR) (okP := okP) hn hctx hP hPB hok.nat
  have r2 := Runs.mul (okR := okR) (okP := okP) (d := FAC) (i := FAC) (j := KR) (σ := σ1) (by
    rw [e1, e2]; exact_mod_cast hok.nat (n.factorial * n) le_rfl)
  set σ2 : St := ⟨update σ1.regs FAC (σ1.regs FAC * σ1.regs KR), σ1.ptrs, σ1.mem⟩
  have hF : σ2.regs FAC = ((n * n.factorial : ℕ) : ℝ) := by simp [σ2, e1, e2]; ring
  have hone2 : σ2.regs ONE = 1 := by
    simp [σ2, update_of_ne (show ONE ≠ FAC by decide), f1.regs ONE (by decide), hctx.2.1]
  obtain ⟨σ3, r3, f3, e3, e4⟩ := clogLoop_spec (okR := okR) (okP := okP) hone2 hF hok.clog
  have r4 := Runs.const (okR := okR) (okP := okP) (d := TS) (c := (s : ℝ)) (σ := σ3) hok.sv
  set σ4 : St := ⟨update σ3.regs TS (s : ℝ), σ3.ptrs, σ3.mem⟩
  have r5 := Runs.add (okR := okR) (okP := okP) (d := PREG) (i := CR) (j := TS) (σ := σ4) (by
    simp [σ4, e4, precision]; exact_mod_cast hok.p)
  set σ5 : St := ⟨update σ4.regs PREG (σ4.regs CR + σ4.regs TS), σ4.ptrs, σ4.mem⟩
  have r6 := Runs.const (okR := okR) (okP := okP) (d := TS) (c := (2 : ℝ) ^ s) (σ := σ5) hok.twos
  set σ6 : St := ⟨update σ5.regs TS ((2 : ℝ) ^ s), σ5.ptrs, σ5.mem⟩
  have r7 := Runs.mul (okR := okR) (okP := okP) (d := POW) (i := PW) (j := TS) (σ := σ6) (by
    simp [σ6, σ5, σ4, e3, precision, pow_add]; exact (by simpa [precision, pow_add] using hok.pow))
  have f := (((((f1.trans (Fr.setReg σ1 FAC _)).trans f3).trans (Fr.setReg σ3 TS _)).trans
    (Fr.setReg σ4 PREG _)).trans (Fr.setReg σ5 TS _)).trans (Fr.setReg σ6 POW (σ6.regs PW * σ6.regs TS))
  refine ⟨_, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 (Runs.seqs_cons r6 (Runs.seqs_cons r7 Runs.seqs_nil))))))).mono
    (by unfold precCost; omega), f.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, ?_⟩
  · simp [σ6, σ5, σ4, e4, precision]
  · simp [σ6, σ5, σ4, e3, precision, pow_add]

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_rnd =====
section

/-!
RAMSCALE: the rounded matrix `C = roundUp (scaleMatrix A X Y) p` (stored row-major in array `C`)
and `S = (∏ X) (∏ Y)`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

abbrev IJ : ℕ := 247
abbrev SR : ℕ := 268

/-- The rounded value of a real `b` at precision `p`, as a real. -/
noncomputable def rval (b : ℝ) (p : ℕ) : ℝ := (((max ⌈b * 2 ^ p⌉ 1 : ℤ) : ℝ)) / 2 ^ p

theorem rval_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (i j : Fin n) :
    ((roundUp B p i j : ℚ) : ℝ) = rval (B i j) p := by
  simp [roundUp, rval]

noncomputable def roundBody : Stmt :=
  seqs [loadIn T1 PU PV, loadArr T2 kX PU, op (.mul T3 T1 T2), loadArr T2 kY PV,
    op (.mul T3 T3 T2), op (.mul YR T3 POW), ceilCode, op (.div T4 MR POW), storeArr kC IJ T4,
    op (.pinc IJ)]

/-- Value hypotheses for one rounded entry `b = a x y`. -/
structure RndOK (okR : ℝ → Prop) (a x y : ℝ) (p : ℕ) : Prop where
  ax : okR (a * x)
  axy : okR (a * x * y)
  yv : okR (a * x * y * 2 ^ p)
  ceil : CeilOK okR (a * x * y * 2 ^ p) (ceilExp (a * x * y * 2 ^ p))
  res : okR (rval (a * x * y) p)

def rsRnd : List ℕ := [T1, T2, T3, YR, MR, HH, LL, DF, TT, HALF, T4]
def psRnd : List ℕ := [Q2, C2, C3, Q1, C1, IJ]

def rbCost (n E : ℕ) : ℕ := 80 * n ^ 2 + 300 * n + 100 + ceilCost E

theorem roundBody_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X Y : Fin n → ℝ} {p : ℕ}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hX : ∀ i : Fin n, arr σ kX i = X i)
    (hY : ∀ j : Fin n, arr σ kY j = Y j) (hPOW : σ.regs POW = 2 ^ p)
    (i j : Fin n) (hU : σ.ptrs PU = (i : ℕ)) (hV : σ.ptrs PV = (j : ℕ))
    (hIJ : σ.ptrs IJ = ((i : ℕ) * n + j : ℕ)) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : RndOK okR (A i j) (X i) (Y j) p) {E : ℕ}
    (hE : ceilExp (A i j * X i * Y j * 2 ^ p) ≤ E) :
    ∃ σ', Runs okR okP roundBody σ σ' (rbCost n E) ∧ Fr rsRnd psRnd [kC] σ σ' ∧
      σ'.ptrs IJ = ((i : ℕ) * n + j : ℕ) + 1 ∧
      σ'.mem = update σ.mem (addr kC ((i : ℕ) * n + j)) (rval (A i j * X i * Y j) p) := by
  have hin := i.2; have hjn := j.2
  have hin2 : (i : ℕ) * n ≤ n * n := Nat.mul_le_mul_right _ i.2.le
  have hin3 : (i : ℕ) * (4 * n + 5) ≤ 4 * (n * n) + 5 * n := by
    have := Nat.mul_le_mul_right (4 * n + 5) i.2.le; nlinarith
  have hPB2 : 64 * (n * n) + 256 * n + 256 ≤ PB := by nlinarith
  have hnn : 0 ≤ n * n := Nat.zero_le _
  obtain ⟨σ1, r1, f1, e1⟩ := loadIn_spec (okR := okR) (okP := okP) (d := T1) (i := PU) (j := PV)
    (by decide) (by decide) hctx.1 hctx.2.2.1 hU hV hP (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hT1 : σ1.regs T1 = A i j := by
    rw [e1]; exact hA i j
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T2) (k := kX) (e := PU)
    (by decide) (σ := σ1) (by rw [f1.ptrs _ (by decide)]; exact hU) hctx1.1 hP (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hT2 : σ2.regs T2 = X i := by rw [e2, f1.arr (by decide) (by simp)]; exact hX i
  have hT1' : σ2.regs T1 = A i j := by rw [f2.regs _ (by decide)]; exact hT1
  have r3 := Runs.mul (okR := okR) (okP := okP) (d := T3) (i := T1) (j := T2) (σ := σ2)
    (by rw [hT1', hT2]; exact hok.ax)
  set σ3 : St := ⟨update σ2.regs T3 (σ2.regs T1 * σ2.regs T2), σ2.ptrs, σ2.mem⟩
  have f3 := (f1.trans f2).trans (Fr.setReg σ2 T3 (σ2.regs T1 * σ2.regs T2))
  have hctx3 := hctx.of_fr f3 (by decide) (by decide)
  obtain ⟨σ4, r4, f4, e4⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T2) (k := kY) (e := PV)
    (by decide) (σ := σ3) (by rw [f3.ptrs _ (by decide)]; exact hV) hctx3.1 hP (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hT2' : σ4.regs T2 = Y j := by rw [e4, f3.arr (by decide) (by simp)]; exact hY j
  have hT3 : σ4.regs T3 = A i j * X i := by rw [f4.regs _ (by decide)]; simp [σ3, hT1', hT2]
  have r5 := Runs.mul (okR := okR) (okP := okP) (d := T3) (i := T3) (j := T2) (σ := σ4)
    (by rw [hT3, hT2']; exact hok.axy)
  set σ5 : St := ⟨update σ4.regs T3 (σ4.regs T3 * σ4.regs T2), σ4.ptrs, σ4.mem⟩
  have f5 := (f3.trans f4).trans (Fr.setReg σ4 T3 (σ4.regs T3 * σ4.regs T2))
  have hPOW5 : σ5.regs POW = 2 ^ p := by rw [f5.regs _ (by decide)]; exact hPOW
  have r6 := Runs.mul (okR := okR) (okP := okP) (d := YR) (i := T3) (j := POW) (σ := σ5)
    (by simp [σ5, hT3, hT2']; rw [show σ4.regs POW = 2 ^ p by
      rw [(f3.trans f4).regs _ (by decide)]; exact hPOW]; exact hok.yv)
  set σ6 : St := ⟨update σ5.regs YR (σ5.regs T3 * σ5.regs POW), σ5.ptrs, σ5.mem⟩
  have f6 := f5.trans (Fr.setReg σ5 YR (σ5.regs T3 * σ5.regs POW))
  have hctx6 := hctx.of_fr f6 (by decide) (by decide)
  have hY6 : σ6.regs YR = A i j * X i * Y j * 2 ^ p := by
    simp only [σ6, update_self]; rw [hPOW5]; simp [σ5, hT3, hT2']
  obtain ⟨σ7, r7, f7, e7⟩ := ceilCode_spec (okR := okR) (okP := okP) (σ := σ6)
    (by show σ6.regs ONE = 1; exact hctx6.2.1) (by rw [hY6]; exact hok.ceil)
  rw [hY6] at r7
  have f7' := f6.trans f7
  have hctx7 := hctx.of_fr f7' (by decide) (by decide)
  have hPOW7 : σ7.regs POW = 2 ^ p := by rw [f7'.regs _ (by decide)]; exact hPOW
  have r8 := Runs.div (okR := okR) (okP := okP) (d := T4) (i := MR) (j := POW) (σ := σ7)
    (by rw [e7, hPOW7, hY6]; exact hok.res) (by rw [hPOW7]; positivity)
  set σ8 : St := ⟨update σ7.regs T4 (σ7.regs MR / σ7.regs POW), σ7.ptrs, σ7.mem⟩
  have f8 := f7'.trans (Fr.setReg σ7 T4 (σ7.regs MR / σ7.regs POW))
  have hctx8 := hctx.of_fr f8 (by decide) (by decide)
  obtain ⟨σ9, r9, f9, e9⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kC) (e := IJ) (r := T4)
    (by decide) (σ := σ8) (by rw [f8.ptrs _ (by decide)]; exact hIJ) hctx8.1 hP (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hIJ9 : σ9.ptrs IJ = ((i : ℕ) * n + j : ℕ) := by rw [(f8.trans f9).ptrs _ (by decide)]; exact hIJ
  have r10 := Runs.pinc (okR := okR) (okP := okP) (q := IJ) (σ := σ9)
    (okP_of hP (by rw [hIJ9]; omega) (by rw [hIJ9]; push_cast; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))))
  refine ⟨_, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 (Runs.seqs_cons r6 (Runs.seqs_cons r7 (Runs.seqs_cons r8 (Runs.seqs_cons r9
    (Runs.seqs_cons r10 Runs.seqs_nil)))))))))).mono (by unfold rbCost ceilCost at *; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))),
    ((f8.trans f9).trans (Fr.setPtr σ9 IJ _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    by simp [hIJ9], ?_⟩
  show σ9.mem = _
  rw [e9]
  have hm8 : σ8.mem = σ.mem := by funext a; exact f8.mem a (by simp)
  rw [hm8]; congr 1
  simp only [σ8, update_self, e7, hPOW7, hY6, rval]


/-- Target contents of `C[e]`. -/
noncomputable def cv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) (p : ℕ) (e : ℕ) : ℝ :=
  if h : e < n * n then
    rval (A ⟨e / n, Nat.div_lt_of_lt_mul h⟩ ⟨e % n, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0)⟩ * X ⟨e / n, Nat.div_lt_of_lt_mul h⟩ * Y ⟨e % n, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0)⟩) p
  else 0

theorem cv_ij {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) (p : ℕ) (i j : Fin n) :
    cv A X Y p ((i : ℕ) * n + j) = rval (A i j * X i * Y j) p := by
  have hj := j.2; have hi := i.2
  have h : (i : ℕ) * n + j < n * n := by nlinarith
  have h1 : ((i : ℕ) * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  have h2 : ((i : ℕ) * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [cv, dif_pos h]
  congr 4 <;> first | (congr 1; exact Fin.ext h1) | (congr 1; exact Fin.ext h2) |
    (congr 2 <;> exact Fin.ext (by assumption))
  all_goals (first | exact Fin.ext h1 | exact Fin.ext h2)

noncomputable def rowInner : Stmt := seq (op (.pset PV 0)) (forUp PV PN roundBody)
noncomputable def roundLoop : Stmt := seqs [op (.pset IJ 0), op (.pset PU 0), forUp PU PN rowInner]

def roundCost' (n E : ℕ) : ℕ := n * (n * (rbCost n E + 3) + 5) + 4

theorem rowInner_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X Y : Fin n → ℝ} {p : ℕ}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hX : ∀ i : Fin n, arr σ kX i = X i)
    (hY : ∀ j : Fin n, arr σ kY j = Y j) (hPOW : σ.regs POW = 2 ^ p)
    (i : Fin n) (hU : σ.ptrs PU = (i : ℕ)) (hIJ : σ.ptrs IJ = ((i : ℕ) * n : ℕ))
    (hC : ∀ e < (i : ℕ) * n, arr σ kC e = cv A X Y p e) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : ∀ i j, RndOK okR (A i j) (X i) (Y j) p) {E : ℕ}
    (hE : ∀ i j, ceilExp (A i j * X i * Y j * 2 ^ p) ≤ E) :
    ∃ σ', Runs okR okP rowInner σ σ' (n * (rbCost n E + 3) + 2) ∧
      Fr rsRnd (psRnd ++ [PV]) [kC] σ σ' ∧ σ'.ptrs IJ = (((i : ℕ) + 1) * n : ℕ) ∧
      ∀ e < ((i : ℕ) + 1) * n, arr σ' kC e = cv A X Y p e := by
  have h0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr rsRnd (psRnd ++ [PV]) [kC] σ x ∧
    x.ptrs IJ = ((i : ℕ) * n + j : ℕ) ∧ ∀ e < (i : ℕ) * n + j, arr x kC e = cv A X Y p e
  obtain ⟨y, hy, ⟨-, fy, ey1, ey2⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := PN) (body := roundBody) 0 n (rbCost n E) J
    (by
      intro j hj x ⟨hc, hf, hij, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1, e2⟩ := roundBody_spec (okR := okR) (okP := okP) hc (hA.of_fr hf)
        (fun i' => by rw [hf.arr (by decide) (by simp <;> decide)]; exact hX i')
        (fun j' => by rw [hf.arr (by decide) (by simp <;> decide)]; exact hY j')
        (by rw [hf.regs _ (by decide)]; exact hPOW) i ⟨j, hj⟩
        (by rw [hf.ptrs _ (by decide)]; exact hU) (by simpa using hxi) hij hP hPB
        (hok i ⟨j, hj⟩) (hE i ⟨j, hj⟩)
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      have fS := Fr.setPtr x1 PV ((0:ℤ) + j + 1)
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr fS (by decide) (by decide),
        ((hf.trans f1).trans fS).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, fun e he' => ?_⟩
      · show (update x1.ptrs PV ((0:ℤ) + j + 1)) IJ = _
        rw [update_of_ne (by decide), e1]; push_cast; ring
      · show x1.mem _ = _
        rw [e2, arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hee : e = (i : ℕ) * n + j
        · rw [if_pos ⟨rfl, hee⟩, hee]; exact (cv_ij A X Y p i ⟨j, hj⟩).symm
        · rw [if_neg (fun h => hee h.2)]; exact he e (by omega))
    σ0 ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
      by simp [σ0, hIJ], fun e he => by simp only [add_zero] at he; exact hC e he⟩
    (by simp [σ0]) (by simp [σ0, update_of_ne (show PN ≠ PV by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seq h0' hy).mono (by nlinarith), fy, by rw [ey1]; push_cast; ring,
    fun e he => ey2 e (by nlinarith)⟩

theorem roundLoop_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X Y : Fin n → ℝ} {p : ℕ}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hX : ∀ i : Fin n, arr σ kX i = X i)
    (hY : ∀ j : Fin n, arr σ kY j = Y j) (hPOW : σ.regs POW = 2 ^ p) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    (hok : ∀ i j, RndOK okR (A i j) (X i) (Y j) p) {E : ℕ}
    (hE : ∀ i j, ceilExp (A i j * X i * Y j * 2 ^ p) ≤ E) :
    ∃ σ', Runs okR okP roundLoop σ σ' (roundCost' n E) ∧
      Fr rsRnd (psRnd ++ [PV, PU]) [kC] σ σ' ∧
      ∀ i j : Fin n, arr σ' kC ((i : ℕ) * n + j) = rval (A i j * X i * Y j) p := by
  have r1 := Runs.pset0 (okR := okR) (okP := okP) (i := IJ) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ.regs, update σ.ptrs IJ 0, σ.mem⟩
  have r2 := Runs.pset0 (okR := okR) (okP := okP) (i := PU) (σ := σ1) (okP_of hP (by omega) (by omega))
  set σ2 : St := ⟨σ1.regs, update σ1.ptrs PU 0, σ1.mem⟩
  have f2 : Fr [] [IJ, PU] [] σ σ2 := ((Fr.setPtr σ IJ 0).trans (Fr.setPtr σ1 PU 0)).mono
    (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  let J : ℕ → St → Prop := fun i x => Ctx n x ∧ Fr rsRnd (psRnd ++ [PV, PU]) [kC] σ x ∧
    x.ptrs IJ = (i * n : ℕ) ∧ ∀ e < i * n, arr x kC e = cv A X Y p e
  obtain ⟨y, hy, ⟨-, fy, -, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PU)
    (hi := PN) (body := rowInner) 0 n (n * (rbCost n E + 3) + 2) J
    (by
      intro i hi x ⟨hc, hf, hij, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1, e2⟩ := rowInner_spec (okR := okR) (okP := okP) hc (hA.of_fr hf)
        (fun i' => by rw [hf.arr (by decide) (by simp <;> decide)]; exact hX i')
        (fun j' => by rw [hf.arr (by decide) (by simp <;> decide)]; exact hY j')
        (by rw [hf.regs _ (by decide)]; exact hPOW) ⟨i, hi⟩ (by simpa using hxi) hij he hP hPB hok hE
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      have fS := Fr.setPtr x1 PU ((0:ℤ) + i + 1)
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr fS (by decide) (by decide),
        ((hf.trans f1).trans fS).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, fun e he' => e2 e he'⟩
      show (update x1.ptrs PU ((0:ℤ) + i + 1)) IJ = _
      rw [update_of_ne (by decide), e1])
    σ2 ⟨hctx.of_fr f2 (by decide) (by decide), f2.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
      by simp [σ2, σ1, update_of_ne (show IJ ≠ PU by decide)], fun e he => by simp at he⟩
    (by simp [σ2]) (by simp [σ2, σ1, update_of_ne (show PN ≠ PU by decide),
      update_of_ne (show PN ≠ IJ by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons hy Runs.seqs_nil))).mono
    (by unfold roundCost'; nlinarith), fy, fun i j => ?_⟩
  rw [ey _ (by have := i.2; have := j.2; nlinarith), cv_ij]


/-! ### `S = (∏ X)(∏ Y)` -/

noncomputable def pp {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (if h : i < n then f ⟨i, h⟩ else 1)

theorem pp_full {n : ℕ} (f : Fin n → ℝ) : pp f n = ∏ i, f i := by
  rw [pp, ← Fin.prod_univ_eq_prod_range (fun i => if h : i < n then f ⟨i, h⟩ else 1) n]
  simp

theorem pp_succ {n : ℕ} (f : Fin n → ℝ) (k : ℕ) (hk : k < n) : pp f (k + 1) = pp f k * f ⟨k, hk⟩ := by
  rw [pp, Finset.prod_range_succ, dif_pos hk]; rfl

def prodLoop (k : ℕ) : Stmt :=
  seq (op (.pset PV 0)) (forUp PV PN (seq (loadArr T2 k PV) (op (.mul SR SR T2))))

theorem prodLoop_spec {k : ℕ} (hk : k < 64) {n : ℕ} {f : Fin n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hf : ∀ i : Fin n, arr σ k i = f i) {c : ℝ} (hc : σ.regs SR = c) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : ∀ j ≤ n, okR (c * pp f j)) :
    ∃ σ', Runs okR okP (prodLoop k) σ σ' (n * (67 * n + 8) + 2) ∧
      Fr [T2, SR] [Q1, C1, PV] [] σ σ' ∧ σ'.regs SR = c * pp f n := by
  have h0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr [T2, SR] [Q1, C1, PV] [] σ x ∧
    x.regs SR = c * pp f j
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := PN) (body := seq (loadArr T2 k PV) (op (.mul SR SR T2))) 0 n (67 * n + 5) J
    (by
      intro j hj x ⟨hc', hfr, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T2) (k := k) (e := PV)
        (by decide) (E := j) (by simpa using hxi) hc'.1 hP (by nlinarith)
      have hT2 : x1.regs T2 = f ⟨j, hj⟩ := by rw [e1, hfr.arr hk (by simp)]; exact hf ⟨j, hj⟩
      have hSR : x1.regs SR = c * pp f j := by rw [f1.regs _ (by decide)]; exact he
      have r2 := Runs.mul (okR := okR) (okP := okP) (d := SR) (i := SR) (j := T2) (σ := x1) (by
        rw [hT2, hSR, mul_assoc, ← pp_succ f j hj]; exact hok (j + 1) hj)
      refine ⟨_, (Runs.seq r1 r2).mono (by omega), by simpa [f1.ptrs PV (by decide)] using hxi,
        by simpa [f1.ptrs PN (by decide)] using hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      have fS := Fr.setPtr ⟨update x1.regs SR (x1.regs SR * x1.regs T2), x1.ptrs, x1.mem⟩ PV
        ((0:ℤ) + j + 1)
      have f2 := (f1.trans (Fr.setReg x1 SR (x1.regs SR * x1.regs T2))).trans fS
      refine ⟨hc'.of_fr f2 (by decide) (by decide), (hfr.trans f2).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      show update x1.regs SR (x1.regs SR * x1.regs T2) SR = _
      rw [update_self, hT2, hSR, pp_succ f j hj, mul_assoc])
    σ0 ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
      by simp [σ0, hc, pp]⟩
    (by simp [σ0]) (by simp [σ0, update_of_ne (show PN ≠ PV by decide), hctx.2.2.1])
  exact ⟨y, (Runs.seq h0' hy).mono (by nlinarith), fy, ey⟩

def sCode : Stmt := seqs [op (.const SR 1), prodLoop kX, prodLoop kY]

theorem sCode_spec {n : ℕ} {X Y : Fin n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hX : ∀ i : Fin n, arr σ kX i = X i) (hY : ∀ j : Fin n, arr σ kY j = Y j) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h1 : okR 1)
    (hokX : ∀ j ≤ n, okR (pp X j)) (hokY : ∀ j ≤ n, okR (pp X n * pp Y j)) :
    ∃ σ', Runs okR okP sCode σ σ' (2 * (n * (67 * n + 8) + 2) + 1) ∧
      Fr [T2, SR] [Q1, C1, PV] [] σ σ' ∧ σ'.regs SR = (∏ i, X i) * (∏ j, Y j) := by
  have r1 := Runs.const (okR := okR) (okP := okP) (d := SR) (c := 1) (σ := σ) h1
  set σ1 : St := ⟨update σ.regs SR 1, σ.ptrs, σ.mem⟩
  have f1 := Fr.setReg σ SR 1
  obtain ⟨σ2, r2, f2, e2⟩ := prodLoop_spec (okR := okR) (okP := okP) (k := kX) (by decide)
    (hctx.of_fr f1 (by decide) (by decide)) (f := X) (fun i => by
      rw [f1.arr (by decide) (by simp)]; exact hX i) (c := 1) (by simp [σ1]) hP hPB
    (fun j hj => by rw [one_mul]; exact hokX j hj)
  have f12 := f1.trans f2
  obtain ⟨σ3, r3, f3, e3⟩ := prodLoop_spec (okR := okR) (okP := okP) (k := kY) (by decide)
    (hctx.of_fr f12 (by decide) (by decide)) (f := Y) (fun i => by
      rw [f12.arr (by decide) (by simp)]; exact hY i) e2 hP hPB
    (fun j hj => by rw [one_mul]; exact hokY j hj)
  refine ⟨σ3, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 Runs.seqs_nil))).mono
    (by omega), (f12.trans f3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
  rw [e3, one_mul, pp_full, pp_full]

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_top =====
section

/-!
RAMSCALE: phase A as one RAM program `phaseA s` and its specification.

Input: `mem[0] = n`, `mem[1 + i n + j] = A i j`.  Output (on success, flag `OK = 1`):
`X` (array 45), `Y` (array 46), `C = roundUp (scaleMatrix A X Y) p` (array 47, row-major),
`p = precision n s` (register `PREG`), `S = (∏ X)(∏ Y)` (register `SR`).
If `scaling A = none`, the flag register `OK` is `0`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

def setupCode : Stmt :=
  seqs [op (.pset Z 0), op (.const ONE 1), op (.load T1 Z), realToPtr T1 PN T5 ONE,
    op (.pcopy P2N PN), op (.pcopy CW PN), incLoop P2N CW]

theorem setupCode_spec {n : ℕ} {σ : St} (h0 : σ.mem 0 = n) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h1 : okR 1) (hnat : ∀ k : ℕ, k ≤ n → okR (k : ℝ)) :
    ∃ σ', Runs okR okP setupCode σ σ' (8 * n + 20) ∧ Fr [ONE, T1, T5] [Z, PN, P2N, CW] [] σ σ' ∧
      Ctx n σ' := by
  have r1 := Runs.pset0 (okR := okR) (okP := okP) (i := Z) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ.regs, update σ.ptrs Z 0, σ.mem⟩
  have r2 := Runs.const (okR := okR) (okP := okP) (d := ONE) (c := 1) (σ := σ1) h1
  set σ2 : St := ⟨update σ1.regs ONE 1, σ1.ptrs, σ1.mem⟩
  have r3 := Runs.load (okR := okR) (okP := okP) (d := T1) (q := Z) (σ := σ2)
  set σ3 : St := ⟨update σ2.regs T1 (σ2.mem (σ2.ptrs Z)), σ2.ptrs, σ2.mem⟩
  have hT1 : σ3.regs T1 = n := by simp [σ3, σ2, σ1, h0]
  have hone3 : σ3.regs ONE = 1 := by
    simp only [σ3, σ2]; rw [update_of_ne (by decide), update_self]
  have r4 := Runs.realToPtr' (okR := okR) (okP := okP) (r := T1) (q := PN) (tmp := T5)
    (by decide) (by decide) (by decide) n hT1 hone3 hnat h1
    (fun k hk => okP_of hP (by omega) (by push_cast; nlinarith))
  set σ4 : St := ⟨update σ3.regs T5 0, update σ3.ptrs PN n, σ3.mem⟩
  have r5 := Runs.pcopy (okR := okR) (okP := okP) (q := P2N) (q' := PN) (σ := σ4)
  set σ5 : St := ⟨σ4.regs, update σ4.ptrs P2N (σ4.ptrs PN), σ4.mem⟩
  have r6 := Runs.pcopy (okR := okR) (okP := okP) (q := CW) (q' := PN) (σ := σ5)
  set σ6 : St := ⟨σ5.regs, update σ5.ptrs CW (σ5.ptrs PN), σ5.mem⟩
  have hPN6 : σ6.ptrs PN = n := by
    simp [σ6, σ5, σ4, update_of_ne (show PN ≠ CW by decide), update_of_ne (show PN ≠ P2N by decide)]
  have hP2N6 : σ6.ptrs P2N = n := by
    simp [σ6, σ5, σ4, update_of_ne (show P2N ≠ CW by decide)]
  have hPN5 : σ5.ptrs PN = n := by
    simp [σ5, σ4, update_of_ne (show PN ≠ P2N by decide)]
  have hCW6 : σ6.ptrs CW = n := by simp only [σ6, update_self]; exact hPN5
  have hZ6 : σ6.ptrs Z = 0 := by
    simp [σ6, σ5, σ4, σ3, σ2, σ1, update_of_ne (show Z ≠ CW by decide),
      update_of_ne (show Z ≠ P2N by decide), update_of_ne (show Z ≠ PN by decide)]
  have r7 := incLoop_spec (okR := okR) (okP := okP) (q := P2N) (c := CW) (by decide) (by decide)
    (by decide) hCW6 hZ6 (fun m hm => ⟨okP_of hP (by rw [hP2N6]; omega)
      (by rw [hP2N6]; push_cast; nlinarith), okP_of hP (by push_cast; nlinarith) (by push_cast; nlinarith)⟩)
  set σ7 : St := ⟨σ6.regs, update (update σ6.ptrs P2N (σ6.ptrs P2N + n)) CW 0, σ6.mem⟩
  refine ⟨σ7, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 (Runs.seqs_cons r6 (Runs.seqs_cons r7 Runs.seqs_nil))))))).mono (by nlinarith),
    ⟨fun r hr => ?_, fun q hq => ?_, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, update_of_ne hr.1, update_of_ne hr.2.1, update_of_ne hr.2.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, update_of_ne hq.1, update_of_ne hq.2.1, update_of_ne hq.2.2.1,
      update_of_ne hq.2.2.2]
  · show (update (update σ6.ptrs P2N (σ6.ptrs P2N + n)) CW 0) Z = 0
    rw [update_of_ne (by decide), update_of_ne (by decide)]; exact hZ6
  · show σ6.regs ONE = 1
    simp only [σ6, σ5, σ4]; rw [update_of_ne (by decide)]; exact hone3
  · show (update (update σ6.ptrs P2N (σ6.ptrs P2N + n)) CW 0) PN = n
    rw [update_of_ne (by decide), update_of_ne (by decide)]; exact hPN6
  · show (update (update σ6.ptrs P2N (σ6.ptrs P2N + n)) CW 0) P2N = ((2 * n : ℕ) : ℤ)
    rw [update_of_ne (by decide), update_self, hP2N6]; push_cast; ring


/-! ### The whole of phase A -/

noncomputable def finalCode (s : ℕ) : Stmt :=
  seqs [bfCode true, xyLoop, precCode s, roundLoop, sCode]

noncomputable def phaseA (s : ℕ) : Stmt :=
  seqs [setupCode, sspCode, ifle OK .skip (finalCode s)]

theorem finalBF_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) :
    finalBF A M = (bfSt true A M (2 * n)).1 := rfl

/-- All value hypotheses of phase A (the values the program may write). -/
structure ValOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) : Prop where
  phase : ∀ M : RowMate n, PhaseOK okR A M
  m1 : okR (-1)
  one : okR 1
  fbf : ∀ M : RowMate n, ∀ k < 2 * n, BFOK okR A M true k (bfSt true A M k)
  fsq : ∀ (M : RowMate n) (j : Fin n), okR (finalBF A M (.inr j) * finalBF A M (.inr j))
  finv : ∀ (M : RowMate n) (j : Fin n), okR (1 / finalBF A M (.inr j))
  prec : PrecOK okR n s
  rnd : ∀ X Y, scaling A = some (X, Y) → ∀ i j, RndOK okR (A i j) (X i) (Y j) (precision n s)
  sx : ∀ X Y, scaling A = some (X, Y) → ∀ j ≤ n, okR (pp X j)
  sy : ∀ X Y, scaling A = some (X, Y) → ∀ j ≤ n, okR (pp X n * pp Y j)

/-- Explicit (polynomial) cost bound; `E` bounds the exponents of the ceiling searches. -/
def costA (n E : ℕ) : ℕ :=
  8 * n + 20 + sspCost n + (bfCost n + (n * (400 * n + 53) + 2) + precCost n + roundCost' n E +
    (2 * (n * (67 * n + 8) + 2) + 1) + 2) + 2

theorem phaseA_spec (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) {σ : St}
    (h0 : σ.mem 0 = n) (hA : Inp A σ) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : ValOK okR A s) {E : ℕ}
    (hE : ∀ X Y, scaling A = some (X, Y) → ∀ i j,
      ceilExp (A i j * X i * Y j * 2 ^ precision n s) ≤ E) :
    ∃ σ', Runs okR okP (phaseA s) σ σ' (costA n E) ∧
      (∀ a : ℤ, -1 ≤ a → σ'.mem a = σ.mem a) ∧
      (scaling A = none → σ'.regs OK = 0) ∧
      (∀ X Y, scaling A = some (X, Y) →
        σ'.regs OK = 1 ∧ (∀ i : Fin n, arr σ' kX i = X i) ∧ (∀ j : Fin n, arr σ' kY j = Y j) ∧
        (∀ i j : Fin n, arr σ' kC ((i : ℕ) * n + j) =
          ((roundUp (scaleMatrix A X Y) (precision n s) i j : ℚ) : ℝ)) ∧
        σ'.regs PREG = (precision n s : ℝ) ∧ σ'.regs SR = (∏ i, X i) * (∏ j, Y j)) := by
  have hpar := (hok.phase (fun _ => none)).walk.pred.arc
  obtain ⟨σ1, r1, f1, hctx1⟩ := setupCode_spec (okR := okR) (okP := okP) h0 hP hPB hok.one hpar.nat
  obtain ⟨σ2, r2, f2, e2⟩ := sspCode_spec (okR := okR) (okP := okP) hctx1 (hA.of_fr f1) hP hPB
    hok.m1 hok.one hok.phase
  have hctx2 := hctx1.of_fr f2 (by decide) (by decide)
  have f12 := f1.trans f2
  cases hs : ssp A with
  | none =>
    rw [hs] at e2; simp only [SRep] at e2
    refine ⟨σ2, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
      (Runs.ifleT (b := finalCode s) (by rw [e2]) Runs.skip) Runs.seqs_nil))).mono
      (by unfold costA; omega), fun a ha => f12.inp ha, fun _ => e2, fun X Y h => ?_⟩
    simp [scaling, hs] at h
  | some M =>
    rw [hs] at e2; simp only [SRep] at e2
    have c0 : ¬ σ2.regs OK ≤ 0 := by rw [e2.1]; norm_num
    have hA2 := hA.of_fr f12
    obtain ⟨σ3, r3, f3, d3, -⟩ := bfCode_spec (okR := okR) (okP := okP) true hctx2 hA2 e2.2 hP hPB
      hpar.zero (hok.phase M).walk.mate1 (hok.fbf M)
    rw [← finalBF_eq] at d3
    have hctx3 := hctx2.of_fr f3 (by decide) (by decide)
    obtain ⟨σ4, r4, f4, x4, y4⟩ := xyLoop_spec (okR := okR) (okP := okP) hctx3 d3 hP hPB hpar.zero
      (hok.fsq M) (hok.finv M)
    have hctx4 := hctx3.of_fr f4 (by decide) (by decide)
    obtain ⟨σ5, r5, f5, p5, w5⟩ := precCode_spec (okR := okR) (okP := okP) s (by omega) hctx4 hP hPB
      hok.prec
    have hctx5 := hctx4.of_fr f5 (by decide) (by decide)
    set X : Fin n → ℝ := fun i => finalBF A M (.inl i)
    set Y : Fin n → ℝ := fun j => 1 / finalBF A M (.inr j)
    have hsc : scaling A = some (X, Y) := by simp [scaling, hs, X, Y]
    have hX5 : ∀ i : Fin n, arr σ5 kX i = X i := fun i => by
      rw [f5.arr (by decide) (by simp)]; exact x4 i
    have hY5 : ∀ j : Fin n, arr σ5 kY j = Y j := fun j => by
      rw [f5.arr (by decide) (by simp)]; exact y4 j
    obtain ⟨σ6, r6, f6, c6⟩ := roundLoop_spec (okR := okR) (okP := okP) hctx5
      (hA2.of_fr ((f3.trans f4).trans f5)) hX5 hY5 w5 hP hPB (hok.rnd X Y hsc) (hE X Y hsc)
    have hctx6 := hctx5.of_fr f6 (by decide) (by decide)
    have hX6 : ∀ i : Fin n, arr σ6 kX i = X i := fun i => by
      rw [f6.arr (by decide) (by simp <;> decide)]; exact hX5 i
    have hY6 : ∀ j : Fin n, arr σ6 kY j = Y j := fun j => by
      rw [f6.arr (by decide) (by simp <;> decide)]; exact hY5 j
    obtain ⟨σ7, r7, f7, s7⟩ := sCode_spec (okR := okR) (okP := okP) hctx6 hX6 hY6 hP hPB hok.one
      (hok.sx X Y hsc) (hok.sy X Y hsc)
    have f37 := (((f3.trans f4).trans f5).trans f6).trans f7
    refine ⟨σ7, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
      (Runs.ifleF (a := .skip) c0 (Runs.seqs_cons r3 (Runs.seqs_cons r4 (Runs.seqs_cons r5
        (Runs.seqs_cons r6 (Runs.seqs_cons r7 Runs.seqs_nil)))))) Runs.seqs_nil))).mono
      (by unfold costA; omega), fun a ha => by rw [f37.inp ha, f12.inp ha],
      fun h => by rw [hsc] at h; exact absurd h (by simp), fun X' Y' h => ?_⟩
    rw [hsc] at h
    obtain ⟨rfl, rfl⟩ : X = X' ∧ Y = Y' := by simpa using h
    refine ⟨by rw [f37.regs _ (by decide)]; exact e2.1, fun i => ?_, fun j => ?_, fun i j => ?_,
      ?_, s7⟩
    · rw [f7.arr (by decide) (by simp)]; exact hX6 i
    · rw [f7.arr (by decide) (by simp)]; exact hY6 j
    · rw [f7.arr (by decide) (by simp), c6, rval_eq]; rfl
    · rw [(f6.trans f7).regs _ (by decide)]; exact p5

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_len =====
section

/-!
RAMSCALE: bit-length toolkit for the values written by phase A.  `wt q = size |num q| + size (den q)`
is subadditive under products and invariant under inversion, so every Bellman–Ford value
(a product of at most `2n` input entries or their inverses) has `wt ≤ 2 + 2 n L`.
-/

namespace DetPermanentApprox.RAM.SC
open DetPermanentApprox.Main (rationalLength inputLength)
open DetPermanentApprox.RAM (size_mul_le size_add_le rationalLength_le_of_mul_eq)

/-- Weight of a rational: bit sizes of numerator and denominator. -/
def wt (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size

theorem wt_le_len (q : ℚ) : wt q ≤ rationalLength q := by
  unfold wt rationalLength; omega

theorem len_le_wt (q : ℚ) : rationalLength q ≤ wt q + 2 := by
  unfold wt rationalLength; omega

theorem wt_mul (q r : ℚ) : wt (q * r) ≤ wt q + wt r := by
  unfold wt
  have hd : (q * r).den ≤ q.den * r.den :=
    Nat.le_of_dvd (Nat.mul_pos q.den_pos r.den_pos) (Rat.mul_den_dvd q r)
  have hn : (q * r).num.natAbs ≤ q.num.natAbs * r.num.natAbs := by
    have h := Rat.num_mul_num_eq_num_mul_gcd q r
    have h2 := congrArg Int.natAbs h
    rw [Int.natAbs_mul (q * r).num, Int.natAbs_natCast] at h2
    rw [← Int.natAbs_mul, h2]
    have hg : 0 < (q.num * r.num).natAbs.gcd (q.den * r.den) :=
      Nat.gcd_pos_of_pos_right _ (Nat.mul_pos q.den_pos r.den_pos)
    exact Nat.le_mul_of_pos_right _ hg
  have := Nat.size_le_size hd; have := Nat.size_le_size hn
  have := size_mul_le q.den r.den; have := size_mul_le q.num.natAbs r.num.natAbs
  omega

theorem wt_inv (q : ℚ) : wt q⁻¹ ≤ wt q := by
  rcases eq_or_ne q 0 with h | h
  · subst h; simp [wt]
  · unfold wt
    have h1 : q⁻¹.num.natAbs = q.den := by
      rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 h)]; simp
    rw [h1, Rat.den_inv_of_ne_zero h]; omega

theorem wt_one_div (q : ℚ) : wt (1 / q) ≤ wt q := by rw [one_div]; exact wt_inv q

theorem wt_zero : wt 0 = 1 := by simp [wt]
theorem wt_one : wt 1 = 2 := by simp [wt]

theorem wt_natCast (m : ℕ) : wt (m : ℚ) = m.size + 1 := by simp [wt]

theorem wt_pow (q : ℚ) (k : ℕ) : wt (q ^ k) ≤ k * wt q + 2 := by
  induction k with
  | zero => simp [wt_one]
  | succ k ih => rw [pow_succ]; have := wt_mul (q ^ k) q; nlinarith

/-- Rational difference. -/
theorem len_sub (q r : ℚ) : rationalLength (q - r) ≤ 2 * (wt q + wt r) + 2 := by
  have hD : 0 < q.den * r.den := Nat.mul_pos q.den_pos r.den_pos
  have hk : (q - r) * ((q.den * r.den : ℕ) : ℚ) = ((q.num * r.den - r.num * q.den : ℤ) : ℚ) := by
    have a1 := Rat.mul_den_eq_num q; have a2 := Rat.mul_den_eq_num r
    push_cast; linear_combination (r.den : ℚ) * a1 - (q.den : ℚ) * a2
  have := rationalLength_le_of_mul_eq (q - r) _ hD _ hk
  have hs : (q.num * r.den - r.num * q.den).natAbs ≤
      q.num.natAbs * r.den + r.num.natAbs * q.den := by
    have := Int.natAbs_sub_le (q.num * r.den) (r.num * q.den)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this; exact this
  have h1 := Nat.size_le_size hs
  have h2 := size_add_le (q.num.natAbs * r.den) (r.num.natAbs * q.den)
  have h3 := size_mul_le q.num.natAbs r.den
  have h4 := size_mul_le r.num.natAbs q.den
  have h5 := size_mul_le q.den r.den
  unfold wt; omega

/-- Natural numbers below `2^k`. -/
theorem len_nat_le (m k : ℕ) (h : m < 2 ^ k) : rationalLength (m : ℚ) ≤ k + 2 := by
  rw [DetPermanentApprox.RAM.rationalLength_natCast]
  have : m.size ≤ k := Nat.size_le.2 h
  omega

/-- Integers of absolute value below `2^k`. -/
theorem len_int_le (z : ℤ) (k : ℕ) (h : z.natAbs < 2 ^ k) : rationalLength (z : ℚ) ≤ k + 2 := by
  unfold rationalLength
  have : z.natAbs.size ≤ k := Nat.size_le.2 h
  simp; omega

end DetPermanentApprox.RAM.SC

end

-- ===== Sol_RAMSCALE_len2 =====
section

/-!
RAMSCALE: weight bounds for the Bellman–Ford values of phase A on a rational matrix.
-/

namespace DetPermanentApprox.RAM.SC
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

/-- `x` is a rational of weight at most `K`. -/
def RW (K : ℕ) (x : ℝ) : Prop := ∃ q : ℚ, x = q ∧ wt q ≤ K

theorem RW.mono {K K' : ℕ} {x : ℝ} (h : RW K x) (hK : K ≤ K') : RW K' x :=
  let ⟨q, hq, hw⟩ := h; ⟨q, hq, hw.trans hK⟩

theorem RW.mul {K K' : ℕ} {x y : ℝ} (h : RW K x) (h' : RW K' y) : RW (K + K') (x * y) := by
  obtain ⟨q, rfl, hq⟩ := h; obtain ⟨r, rfl, hr⟩ := h'
  exact ⟨q * r, by push_cast; ring, (wt_mul q r).trans (by omega)⟩

theorem RW.max {K : ℕ} {x y : ℝ} (h : RW K x) (h' : RW K y) : RW K (max x y) := by
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy]; exact h'
  · rw [max_eq_left hxy]; exact h

theorem RW.inv {K : ℕ} {x : ℝ} (h : RW K x) : RW K (1 / x) := by
  obtain ⟨q, rfl, hq⟩ := h
  exact ⟨1 / q, by push_cast; ring, (wt_one_div q).trans hq⟩

theorem RW.zero {K : ℕ} (h : 1 ≤ K) : RW K 0 := ⟨0, by simp, by rw [wt_zero]; exact h⟩
theorem RW.one {K : ℕ} (h : 2 ≤ K) : RW K 1 := ⟨1, by simp, by rw [wt_one]; exact h⟩
theorem RW.nat (m : ℕ) : RW (m.size + 1) (m : ℝ) := ⟨m, by simp, by rw [wt_natCast]⟩

theorem RW.maxFold {V : Type} {K : ℕ} (L : List V) (f : V → ℝ) (b : ℝ) (hb : RW K b)
    (hf : ∀ u ∈ L, RW K (f u)) : RW K (maxFold L f b) := by
  induction L generalizing b with
  | nil => exact hb
  | cons u L ih =>
    exact ih (Max.max b (f u)) (hb.max (hf u (by simp))) (fun v hv => hf v (by simp [hv]))

variable {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ)

/-- The real matrix of a rational one. -/
def Ar : Matrix (Fin n) (Fin n) ℝ := fun i j => (Aq i j : ℝ)

theorem arc_RW (fin : Bool) (M : RowMate n) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : ∀ i j, wt (Aq i j) ≤ L) (u v : Vertex n) : RW L (arcOf fin (Ar Aq) M u v) := by
  have hA : ∀ i j, RW L (Ar Aq i j) := fun i j => ⟨Aq i j, rfl, hL i j⟩
  cases fin <;> cases u <;> cases v <;>
    simp only [arcOf, finalArc, phaseArc, Bool.false_eq_true, if_true, if_false] <;>
    first | exact RW.zero hL1 | exact hA _ _ |
      (split_ifs <;> (first | exact RW.zero hL1 | exact (hA _ _).inv | exact hA _ _))

theorem init_RW (fin : Bool) (M : RowMate n) (w : Vertex n) : RW 2 (initOf fin M w) := by
  cases fin <;> cases w <;> simp only [initOf, finalInit, phaseInit, Bool.false_eq_true,
    if_true, if_false] <;> first | exact RW.zero (by norm_num) | exact RW.one le_rfl |
    (split_ifs <;> (first | exact RW.zero (by norm_num) | exact RW.one le_rfl))

/-- Bellman–Ford values after `k` rounds have weight at most `2 + k L`. -/
theorem bfSt_RW (fin : Bool) (M : RowMate n) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : ∀ i j, wt (Aq i j) ≤ L) (k : ℕ) (w : Vertex n) :
    RW (2 + k * L) ((bfSt fin (Ar Aq) M k).1 w) := by
  induction k generalizing w with
  | zero => simpa [bfSt, bfRun] using init_RW fin M w
  | succ k ih =>
    show RW _ (maxFold (vlist n) (fun u => (bfSt fin (Ar Aq) M k).1 u * arcOf fin (Ar Aq) M u w)
      ((bfSt fin (Ar Aq) M k).1 w))
    apply RW.maxFold
    · exact (ih w).mono (by nlinarith)
    · intro u _
      exact ((ih u).mul (arc_RW Aq fin M hL1 hL u w)).mono (by nlinarith)

theorem mfold_RW (fin : Bool) (M : RowMate n) {L : ℕ} (hL1 : 1 ≤ L)
    (hL : ∀ i j, wt (Aq i j) ≤ L) (k u : ℕ) (x : Vertex n) :
    RW (2 + (k + 1) * L) (mfold (bfSt fin (Ar Aq) M k).1 (arcOf fin (Ar Aq) M) u x) := by
  unfold mfold
  apply RW.maxFold
  · exact (bfSt_RW Aq fin M hL1 hL k x).mono (by nlinarith)
  · intro w _
    exact ((bfSt_RW Aq fin M hL1 hL k w).mul (arc_RW Aq fin M hL1 hL w x)).mono (by nlinarith)


theorem bfSt_lev (fin : Bool) (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (k : ℕ) (w : Vertex n) :
    (bfSt fin A M k).2 w ≤ k := by
  induction k generalizing w with
  | zero => simp [bfSt, bfRun]
  | succ k ih =>
    show (if _ then k + 1 else (bfSt fin A M k).2 w) ≤ k + 1
    split_ifs
    · exact le_rfl
    · exact (ih w).trans (Nat.le_succ k)

theorem RW.mateVal (o : Option (Fin n)) : RW (n + 2) (mateVal o) := by
  cases o with
  | none => exact ⟨-1, by simp [SCM.mateVal], by simp [wt]⟩
  | some j =>
    refine ((RW.nat (j : ℕ)).mono ?_).mono le_rfl
    have : (j : ℕ).size ≤ j := Nat.size_le.2 Nat.lt_two_pow_self
    omega

theorem RW.natle (m : ℕ) {K : ℕ} (h : m.size + 1 ≤ K) : RW K (m : ℝ) := (RW.nat m).mono h

theorem size_le_of_lt_pow {m k : ℕ} (h : m < 2 ^ k) : m.size ≤ k := Nat.size_le.2 h

/-! ### Trace predicate -/

/-- Rational with bounded `rationalLength`. -/
def TR (B : ℕ) (v : ℝ) : Prop := ∃ q : ℚ, v = q ∧ rationalLength q ≤ B

theorem TR.of_RW {K B : ℕ} {x : ℝ} (h : RW K x) (hB : K + 2 ≤ B) : TR B x := by
  obtain ⟨q, rfl, hq⟩ := h; exact ⟨q, rfl, (len_le_wt q).trans (by omega)⟩

theorem TR.sub {K K' B : ℕ} {x y : ℝ} (h : RW K x) (h' : RW K' y) (hB : 2 * (K + K') + 2 ≤ B) :
    TR B (x - y) := by
  obtain ⟨q, rfl, hq⟩ := h; obtain ⟨r, rfl, hr⟩ := h'
  exact ⟨q - r, by push_cast; ring, (len_sub q r).trans (by omega)⟩

theorem TR.sq_sub {K K' B : ℕ} {x y : ℝ} (h : RW K x) (h' : RW K' y)
    (hB : 4 * (K + K') + 8 ≤ B) : TR B ((x - y) * (x - y)) := by
  obtain ⟨q, rfl, hq⟩ := h; obtain ⟨r, rfl, hr⟩ := h'
  refine ⟨(q - r) * (q - r), by push_cast; ring, ?_⟩
  have h1 := len_sub q r; have h2 := wt_le_len (q - r); have h3 := wt_mul (q - r) (q - r)
  have h4 := len_le_wt ((q - r) * (q - r))
  omega

/-- The global bound. -/
def Bnd (n L s E : ℕ) : ℕ :=
  8 * (n + 1) * (2 + (2 * n + 1) * L) + 4 * precision n s + 4 * E + 8 * n * n + 64


theorem Bnd_K0 (n L s E : ℕ) : 8 * (2 + (2 * n + 1) * L) + 64 ≤ Bnd n L s E := by
  unfold Bnd; nlinarith [Nat.zero_le (n * (2 + (2 * n + 1) * L))]

theorem Bnd_n (n L s E : ℕ) : 8 * n * n + 16 * n + 64 ≤ Bnd n L s E := by
  unfold Bnd; nlinarith [Nat.zero_le ((n + 1) * (2 * n + 1) * L)]

theorem Bnd_S (n L s E : ℕ) : 2 * n * (2 + 2 * n * L) + 2 * L + 8 ≤ Bnd n L s E := by
  unfold Bnd; nlinarith [Nat.zero_le (n * L), Nat.zero_le (n * n * L)]

theorem Bnd_pE (n L s E : ℕ) : 4 * (2 + (2 * n + 1) * L) + 4 * precision n s + 4 * E + 64 ≤
    Bnd n L s E := by
  unfold Bnd; nlinarith [Nat.zero_le (n * (2 + (2 * n + 1) * L))]

theorem A_RW {L : ℕ} (hL : ∀ i j, wt (Aq i j) ≤ L) (i j : Fin n) : RW L (Ar Aq i j) :=
  ⟨Aq i j, rfl, hL i j⟩

theorem arcOK_TR (M : RowMate n) {L s E : ℕ} (hL1 : 1 ≤ L) (hL : ∀ i j, wt (Aq i j) ≤ L) :
    ArcOK (TR (Bnd n L s E)) (Ar Aq) M := by
  have hK := Bnd_K0 n L s E; have hn := Bnd_n n L s E
  have hsz : ∀ k ≤ n, RW (n + 1) (k : ℝ) := fun k hk => RW.natle k (by
    have : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
    omega)
  refine ⟨(RW.zero (K := 1) le_rfl).mono le_rfl |> fun h => TR.of_RW h (by omega),
    fun k hk => TR.of_RW (hsz k hk) (by nlinarith), fun i j hj => TR.sub (RW.mateVal _) (hsz j hj)
      (by nlinarith), fun i j hj => TR.sq_sub (RW.mateVal _) (hsz j hj) (by nlinarith),
    fun i j => TR.of_RW ((A_RW Aq hL i j).mul (A_RW Aq hL i j)) (by nlinarith),
    fun i j => TR.of_RW (A_RW Aq hL i j).inv (by nlinarith)⟩

theorem bfOK_TR (fin : Bool) (M : RowMate n) {L s E : ℕ} (hL1 : 1 ≤ L)
    (hL : ∀ i j, wt (Aq i j) ≤ L) (k : ℕ) (hk : k < 2 * n) :
    BFOK (TR (Bnd n L s E)) (Ar Aq) M fin k (bfSt fin (Ar Aq) M k) := by
  have hK := Bnd_K0 n L s E; have hn := Bnd_n n L s E
  have hkL : k * L ≤ 2 * n * L := Nat.mul_le_mul_right _ hk.le
  have hk1L : (k + 1) * L ≤ 2 * n * L := Nat.mul_le_mul_right _ hk
  have hd := bfSt_RW Aq fin M hL1 hL k
  have hd1 := bfSt_RW Aq fin M hL1 hL (k + 1)
  have ha := arc_RW Aq fin M hL1 hL
  have hm := mfold_RW Aq fin M hL1 hL k
  refine ⟨⟨arcOK_TR Aq M hL1 hL, fun w x => TR.of_RW ((hd w).mul (ha w x)) (by nlinarith),
    fun w x => TR.sub ((hd w).mul (ha w x)) (hm _ x) (by nlinarith)⟩,
    fun j hj => TR.of_RW (RW.natle j (K := 2 * n + 2) (by
      have : j.size ≤ j := Nat.size_le.2 Nat.lt_two_pow_self
      omega)) (by nlinarith),
    fun x => TR.sub (hd1 x) (hd x) (by nlinarith)⟩


theorem phaseOK_TR (M : RowMate n) {L s E : ℕ} (hL1 : 1 ≤ L) (hL : ∀ i j, wt (Aq i j) ≤ L) :
    PhaseOK (TR (Bnd n L s E)) (Ar Aq) M := by
  have hK := Bnd_K0 n L s E; have hn := Bnd_n n L s E
  have hd := bfSt_RW Aq false M hL1 hL (2 * n)
  have hD : ∀ w, RW (2 + 2 * n * L) ((phaseBF (Ar Aq) M).1 w) := fun w => by
    rw [phaseBF_eq]; exact hd w
  have hlev : ∀ w, RW (2 * n + 1) ((phaseBF (Ar Aq) M).2 w : ℝ) := fun w => RW.natle _ (by
    have h1 := bfSt_lev false (Ar Aq) M (2 * n) w
    have : ((phaseBF (Ar Aq) M).2 w).size ≤ (phaseBF (Ar Aq) M).2 w :=
      Nat.size_le.2 Nat.lt_two_pow_self
    rw [phaseBF_eq] at this ⊢; omega)
  refine ⟨fun k hk => bfOK_TR Aq false M hL1 hL k hk, ⟨⟨arcOK_TR Aq M hL1 hL,
    TR.of_RW (RW.one (K := 2) le_rfl) (by omega),
    fun i j => TR.of_RW ((hD _).mul (A_RW Aq hL i j)) (by nlinarith),
    fun i j => TR.sub ((hD _).mul (A_RW Aq hL i j)) (hD _) (by nlinarith),
    fun i j => TR.sq_sub ((hD _).mul (A_RW Aq hL i j)) (hD _) (by nlinarith),
    fun i j => TR.sub (hlev _) (hlev _) (by nlinarith)⟩, fun i => ?_⟩,
    fun a b => TR.sub (hD _) (hD _) (by nlinarith)⟩
  cases h : M i with
  | none =>
    rw [show SCM.mateVal (none : Option (Fin n)) + 1 = 0 by simp [SCM.mateVal]]
    exact TR.of_RW (RW.zero (K := 1) le_rfl) (by omega)
  | some j =>
    have : ((j : ℕ) + 1).size ≤ (j : ℕ) + 1 := Nat.size_le.2 Nat.lt_two_pow_self
    have hj := j.2
    exact by
      have := TR.of_RW (B := Bnd n L s E) (RW.natle ((j : ℕ) + 1) (K := n + 2) (by omega))
        (by nlinarith)
      simpa [SCM.mateVal] using this

theorem nfact_lt (n : ℕ) (hn : 1 ≤ n) : n * n.factorial < 2 ^ (n * (n + 1)) := by
  have h1 : n * n.factorial ≤ n ^ (n + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
  have h2 : n ^ (n + 1) < (2 ^ n) ^ (n + 1) :=
    Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  rw [← pow_mul] at h2; omega

theorem precOK_TR {L s E : ℕ} (hn : 1 ≤ n) : PrecOK (TR (Bnd n L s E)) n s := by
  have hB := Bnd_n n L s E; have hpE := Bnd_pE n L s E
  have hF := nfact_lt n hn
  have hc : Nat.clog 2 (n * n.factorial) ≤ n * (n + 1) := Nat.clog_le_of_le_pow hF.le
  have hp : s ≤ precision n s := by unfold precision; omega
  have hcp : Nat.clog 2 (n * n.factorial) ≤ precision n s := by unfold precision; omega
  have h2pow : ∀ j : ℕ, (2 ^ j).size + 1 ≤ j + 2 := fun j => by
    have : (2 ^ j).size ≤ j + 1 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  have hsz : ∀ m : ℕ, m.size ≤ m := fun m => Nat.size_le.2 Nat.lt_two_pow_self
  refine ⟨fun m hm => TR.of_RW (RW.natle m (K := n * (n + 1) + 1) (by
      have : m < 2 ^ (n * (n + 1)) := by rw [mul_comm] at hm; omega
      have := Nat.size_le.2 this; omega)) (by nlinarith),
    fun j hj => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := TR.of_RW (B := Bnd n L s E) (RW.natle (2 ^ j) (h2pow j)) (by nlinarith)
    simpa using this
  · exact TR.of_RW (RW.natle j (K := j + 1) (by have := hsz j; omega)) (by nlinarith)
  · have h1 := RW.natle (n * n.factorial) (K := n * (n + 1) + 1) (by
      have := Nat.size_le.2 hF; omega)
    have h2 := RW.natle (2 ^ j) (h2pow j)
    have := TR.sub (B := Bnd n L s E) h1 h2 (by nlinarith)
    simpa using this
  · exact TR.of_RW (RW.natle s (K := s + 1) (by have := hsz s; omega)) (by omega)
  · exact TR.of_RW (RW.natle _ (K := precision n s + 1) (by have := hsz (precision n s); omega))
      (by omega)
  · have := TR.of_RW (B := Bnd n L s E) (RW.natle (2 ^ s) (h2pow s)) (by omega)
    simpa using this
  · have := TR.of_RW (B := Bnd n L s E) (RW.natle (2 ^ precision n s) (h2pow _)) (by omega)
    simpa using this


theorem scaling_some {A : Matrix (Fin n) (Fin n) ℝ} {X Y : Fin n → ℝ}
    (h : scaling A = some (X, Y)) :
    ∃ M : RowMate n, X = (fun i => finalBF A M (.inl i)) ∧ Y = (fun j => 1 / finalBF A M (.inr j)) := by
  unfold scaling at h
  cases hs : ssp A with
  | none => simp [hs] at h
  | some M =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨M, h.1.symm, h.2.symm⟩

theorem RW.pow2 (p : ℕ) : RW (p + 2) ((2 : ℝ) ^ p) := by
  have := RW.natle (2 ^ p) (K := p + 2) (by
    have : (2 ^ p).size ≤ p + 1 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega)
  simpa using this

theorem rndOK_TR {L s E : ℕ} (hL1 : 1 ≤ L) (hL : ∀ i j, wt (Aq i j) ≤ L) {X Y : Fin n → ℝ}
    (hXY : scaling (Ar Aq) = some (X, Y))
    (hE : ∀ i j, ceilExp (Ar Aq i j * X i * Y j * 2 ^ precision n s) ≤ E) (i j : Fin n) :
    RndOK (TR (Bnd n L s E)) (Ar Aq i j) (X i) (Y j) (precision n s) := by
  have hK := Bnd_K0 n L s E; have hpE := Bnd_pE n L s E
  obtain ⟨M, rfl, rfl⟩ := scaling_some hXY
  beta_reduce at hE ⊢
  have hd : ∀ w, RW (2 + 2 * n * L) (finalBF (Ar Aq) M w) := fun w => by
    rw [finalBF_eq]; exact bfSt_RW Aq true M hL1 hL (2 * n) w
  set p := precision n s
  have hax := (A_RW Aq hL i j).mul (hd (.inl i))
  have haxy := hax.mul (hd (.inr j)).inv
  have hy := haxy.mul (RW.pow2 p)
  set y := Ar Aq i j * finalBF (Ar Aq) M (.inl i) * (1 / finalBF (Ar Aq) M (.inr j)) * 2 ^ p
  have hk := hE i j
  set k := ceilExp y
  have hmk : ∀ m : ℕ, m ≤ 2 ^ k + 1 → RW (E + 3) (m : ℝ) := fun m hm => RW.natle m (by
    have h1 : 2 ^ k + 1 < 2 ^ (k + 2) := by
      have := Nat.one_le_two_pow (n := k); rw [pow_add]; omega
    have : m.size ≤ k + 2 := Nat.size_le.2 (by omega)
    omega)
  refine ⟨TR.of_RW hax (by nlinarith), TR.of_RW haxy (by nlinarith), TR.of_RW hy (by nlinarith),
    ⟨fun m hm => TR.of_RW (hmk m hm) (by omega), fun m hm => TR.sub hy (hmk m (Nat.le_succ_of_le hm))
      (by nlinarith), TR.of_RW (K := 3) (RW.natle 2 (by have := Nat.size_le.2 (show 2 < 2 ^ 2 by norm_num); omega)).inv (by omega)⟩, ?_⟩
  -- the rounded value
  set z : ℤ := max ⌈y⌉ 1 with hz
  have hz1 : 1 ≤ z := le_max_right _ _
  have hzk : z ≤ 2 ^ k := by
    rcases le_or_gt y 0 with hy0 | hy0
    · have : ⌈y⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hy0)
      rw [hz, max_eq_right (by omega)]; exact_mod_cast Nat.one_le_two_pow
    · have hc : ⌈y⌉₊ ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
      have hceil : (⌈y⌉₊ : ℤ) = ⌈y⌉ := by
        rw [← Int.ceil_toNat, Int.toNat_of_nonneg (Int.ceil_nonneg hy0.le)]
      have : 1 ≤ ⌈y⌉ := by rw [← hceil]; exact_mod_cast Nat.ceil_pos.2 hy0
      rw [hz, max_eq_left this, ← hceil]; exact_mod_cast hc
  refine ⟨(z : ℚ) / 2 ^ p, ?_, ?_⟩
  · simp only [rval]; rw [← hz]; push_cast; rfl
  · have hq : ((z : ℚ) / 2 ^ p) * ((2 ^ p : ℕ) : ℚ) = (z : ℚ) := by push_cast; field_simp
    have := DetPermanentApprox.RAM.rationalLength_le_of_mul_eq _ _ (by positivity) _ hq
    have h1 : z.natAbs.size ≤ k + 1 := Nat.size_le.2 (by
      have e1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
      have e2 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
      have : z.natAbs ≤ 2 ^ k := by omega
      have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega)
    have h2 : (2 ^ p).size ≤ p + 1 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega

theorem pp_RW {f : Fin n → ℝ} {D : ℕ} (hD : 2 ≤ D) (hf : ∀ i, RW D (f i)) (j : ℕ) :
    RW (2 + j * D) (pp f j) := by
  induction j with
  | zero => simpa [pp] using RW.one (K := 2) le_rfl
  | succ j ih =>
    rw [pp, Finset.prod_range_succ, ← pp]
    have h2 : RW D (if h : j < n then f ⟨j, h⟩ else 1) := by
      split_ifs
      · exact hf _
      · exact RW.one hD
    exact (ih.mul h2).mono (by nlinarith)

/-- **All values written by phase A on a rational matrix have bounded `rationalLength`.** -/
theorem valOK_TR (s E : ℕ) (hn : 1 ≤ n) {L : ℕ} (hL1 : 1 ≤ L) (hL : ∀ i j, wt (Aq i j) ≤ L)
    (hE : ∀ X Y, scaling (Ar Aq) = some (X, Y) → ∀ i j,
      ceilExp (Ar Aq i j * X i * Y j * 2 ^ precision n s) ≤ E) :
    ValOK (TR (Bnd n L s E)) (Ar Aq) s := by
  have hK := Bnd_K0 n L s E; have hS := Bnd_S n L s E
  have hd : ∀ (M : RowMate n) w, RW (2 + 2 * n * L) (finalBF (Ar Aq) M w) := fun M w => by
    rw [finalBF_eq]; exact bfSt_RW Aq true M hL1 hL (2 * n) w
  refine ⟨fun M => phaseOK_TR Aq M hL1 hL, ⟨-1, by simp, by simp [DetPermanentApprox.Main.rationalLength]; omega⟩,
    TR.of_RW (RW.one (K := 2) le_rfl) (by omega),
    fun M k hk => bfOK_TR Aq true M hL1 hL k hk,
    fun M j => TR.of_RW ((hd M _).mul (hd M _)) (by nlinarith),
    fun M j => TR.of_RW (hd M _).inv (by nlinarith), precOK_TR hn,
    fun X Y h => rndOK_TR Aq hL1 hL h (hE X Y h), fun X Y h j hj => ?_, fun X Y h j hj => ?_⟩
  · obtain ⟨M, rfl, rfl⟩ := scaling_some h
    have := pp_RW (D := 2 + 2 * n * L) (by omega) (fun i => hd M (.inl i)) j
    have hjn : j * (2 + 2 * n * L) ≤ n * (2 + 2 * n * L) := Nat.mul_le_mul_right _ hj
    exact TR.of_RW this (by nlinarith)
  · obtain ⟨M, rfl, rfl⟩ := scaling_some h
    have h1 := pp_RW (D := 2 + 2 * n * L) (by omega) (fun i => hd M (.inl i)) n
    have h2 := pp_RW (D := 2 + 2 * n * L) (by omega) (fun i => (hd M (.inr i)).inv) j
    have hjn : j * (2 + 2 * n * L) ≤ n * (2 + 2 * n * L) := Nat.mul_le_mul_right _ hj
    exact TR.of_RW (h1.mul h2) (by nlinarith)

end DetPermanentApprox.RAM.SC

end

-- ===== Sol_RAMSCALE_main =====
section

/-!
RAMSCALE: phase A on a rational matrix — execution under the trace bound `TraceOK B` with an
explicit `B = O(n² (L + 1) + s + E)`, where `L` bounds the `rationalLength` of the entries and `E`
bounds the exponents `ceilExp` of the rounding searches.
-/

namespace DetPermanentApprox.RAM.SC
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

theorem Bnd_le {n : ℕ} (hn : 1 ≤ n) (L s E : ℕ) :
    Bnd n L s E ≤ 48 * n ^ 2 * (L + 1) + 4 * s + 4 * E + 64 := by
  have hc : Nat.clog 2 (n * n.factorial) ≤ n * (n + 1) := Nat.clog_le_of_le_pow (nfact_lt n hn).le
  unfold Bnd precision
  have h1 : (n + 1) * (2 * n + 1) ≤ 6 * n ^ 2 := by nlinarith
  have h2 : 8 * (n + 1) * (2 + (2 * n + 1) * L) = 16 * (n + 1) + 8 * ((n + 1) * (2 * n + 1)) * L := by
    ring
  have h3 : 8 * ((n + 1) * (2 * n + 1)) * L ≤ 48 * n ^ 2 * L := by
    have := Nat.mul_le_mul_right L h1; nlinarith
  nlinarith

theorem ptrOK_size {n : ℕ} {B : ℕ} (hB : 2 * n + 12 ≤ B) :
    PtrOK (fun z : ℤ => z.natAbs.size ≤ B) (64 * (n + 2) ^ 2) := by
  intro z hz
  have h1 : z.natAbs ≤ 64 * (n + 2) ^ 2 := by
    have := abs_le.1 hz; omega
  have h2 : 64 * (n + 2) ^ 2 < 2 ^ (2 * n + 11) := by
    have h3 : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have h4 : (n + 2) ^ 2 < (2 ^ (n + 2)) ^ 2 := Nat.pow_lt_pow_left h3 (by norm_num)
    have : (2 : ℕ) ^ (2 * n + 11) = 64 * (2 ^ (n + 2)) ^ 2 * 2 := by
      rw [← pow_mul]; rw [show 2 * n + 11 = 6 + (n + 2) * 2 + 1 by ring, pow_add, pow_add]; ring
    rw [this]; nlinarith
  have := Nat.size_le.2 (lt_of_le_of_lt h1 h2)
  show z.natAbs.size ≤ B; omega

/-- **Phase A on a rational matrix, under the trace bound.**  Starting from a state holding
`n` at `mem 0` and `A` at `mem (1 + i n + j)`, in which every value is rational of length at most
`B = Bnd n L s E` (≤ `48 n² (L+1) + 4 s + 4 E + 64`), the program `phaseA s` runs in at most
`costA n E` steps while every visited state satisfies `TraceOK B`, and produces the outputs of
`scaling`, `roundUp`, `precision`, and `S = (∏ X)(∏ Y)`. -/
theorem phaseA_rational (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (Aq : Matrix (Fin n) (Fin n) ℚ) {L : ℕ}
    (hL : ∀ i j, rationalLength (Aq i j) ≤ L) {E : ℕ}
    (hE : ∀ X Y, scaling (Ar Aq) = some (X, Y) → ∀ i j,
      ceilExp (Ar Aq i j * X i * Y j * 2 ^ precision n s) ≤ E)
    {σ : St} (h0 : σ.mem 0 = n) (hA : Inp (Ar Aq) σ) (hσ : TraceOK (Bnd n L s E) σ) :
    ∃ σ' t, Exec (TraceOK (Bnd n L s E)) (SC.phaseA s) σ σ' t ∧ t ≤ costA n E ∧
      (∀ a : ℤ, -1 ≤ a → σ'.mem a = σ.mem a) ∧
      (scaling (Ar Aq) = none → σ'.regs OK = 0) ∧
      (∀ X Y, scaling (Ar Aq) = some (X, Y) →
        σ'.regs OK = 1 ∧ (∀ i : Fin n, arr σ' kX i = X i) ∧ (∀ j : Fin n, arr σ' kY j = Y j) ∧
        (∀ i j : Fin n, arr σ' kC ((i : ℕ) * n + j) =
          ((roundUp (scaleMatrix (Ar Aq) X Y) (precision n s) i j : ℚ) : ℝ)) ∧
        σ'.regs PREG = (precision n s : ℝ) ∧ σ'.regs SR = (∏ i, X i) * (∏ j, Y j)) := by
  have hL' : ∀ i j, wt (Aq i j) ≤ L := fun i j => (wt_le_len _).trans (hL i j)
  have hL1 : 1 ≤ L := by
    have := hL ⟨0, by omega⟩ ⟨0, by omega⟩
    have := DetPermanentApprox.RAM.one_le_rationalLength (Aq ⟨0, by omega⟩ ⟨0, by omega⟩)
    omega
  have hok := valOK_TR Aq s E (by omega) hL1 hL' hE
  have hB : 2 * n + 12 ≤ Bnd n L s E := by have := Bnd_n n L s E; nlinarith
  obtain ⟨σ', hr, hm, hn', hs⟩ := phaseA_spec (okR := TR (Bnd n L s E))
    (okP := fun z : ℤ => z.natAbs.size ≤ Bnd n L s E) s hn (Ar Aq) h0 hA (ptrOK_size hB) le_rfl hok hE
  obtain ⟨t, he, ht⟩ := hr hσ
  exact ⟨σ', t, he, ht, hm, hn', hs⟩

/-- Polynomial form of the cost bound: `O(n⁶) + 20 n² E`. -/
theorem costA_le {n : ℕ} (hn : 1 ≤ n) (E : ℕ) :
    costA n E ≤ 100000 * (n + 1) ^ 6 + 20 * n ^ 2 * E := by
  have hc : Nat.clog 2 (n * n.factorial) ≤ n * (n + 1) := Nat.clog_le_of_le_pow (nfact_lt n hn).le
  unfold costA sspCost phaseCost bfCost roundCost relaxCost arcCost chooseCost walkCost stepCost
    predCost precCost roundCost' rbCost ceilCost
  generalize Nat.clog 2 (n * n.factorial) = c at hc ⊢
  ring_nf
  ring_nf at hc
  nlinarith [Nat.zero_le (n ^ 6), Nat.zero_le (n^5), Nat.zero_le (n ^ 4), Nat.zero_le (n^3), Nat.zero_le (n^2), Nat.zero_le (n ^ 2 * E)]

end DetPermanentApprox.RAM.SC


end


