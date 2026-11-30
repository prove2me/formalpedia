-- Prove2me | Definitions.hex_b7.hex_f5.Def_DetPermanentApprox_P_03a_ramscaleB
-- name    : DetPermanentApprox_P_03a_ramscaleB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:42:12.668415+00:00
-- url     : https://prove2.me/theorems/b7f52403-f56d-47d8-aa08-dfe3b2f7648d
-- title:
--   Phase A on the real RAM, part 2: column choice, tight predecessors, augmenting walks, phases
-- statement:
--   Verified real-RAM programs for the remaining steps of one successive-shortest-path phase (choice of the free column, tight predecessor search, backward walk and augmentation) and for the whole assignment loop, matching the functional definitions of `DetPermanentApprox_Alg_Scale`.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_d2.hex_42.Def_DetPermanentApprox_P_02_ramscaleA

-- ===== Sol_RAMSCALE_choose =====
section

/-!
RAMSCALE: `chooseCol M d` — the free column with largest positive value.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

abbrev NF : ℕ := 231
abbrev FOUND : ℕ := 232
abbrev BV : ℕ := 233
abbrev BEST : ℕ := 224
abbrev W : ℕ := 225
abbrev CW : ℕ := 226

/-! ### Mirror: prefix of the `chooseCol` fold -/

open Classical in
noncomputable def ccPre {n : ℕ} (M : RowMate n) (d : Vertex n → ℝ) (j : ℕ) : Option (Fin n) :=
  ((List.finRange n).take j).foldl
    (fun best j =>
      if colFree M j ∧ 0 < d (.inr j) ∧
          (match best with | none => True | some b => d (.inr b) < d (.inr j))
      then some j else best) none

theorem ccPre_full {n : ℕ} (M : RowMate n) (d : Vertex n → ℝ) : ccPre M d n = chooseCol M d := by
  simp only [ccPre, chooseCol]
  rw [List.take_of_length_le (by simp)]
  congr 1

open Classical in
theorem ccPre_succ {n : ℕ} (M : RowMate n) (d : Vertex n → ℝ) (j : ℕ) (hj : j < n) :
    ccPre M d (j + 1) =
      if colFree M ⟨j, hj⟩ ∧ 0 < d (.inr ⟨j, hj⟩) ∧
          (match ccPre M d j with | none => True | some b => d (.inr b) < d (.inr ⟨j, hj⟩))
      then some ⟨j, hj⟩ else ccPre M d j := by
  simp only [ccPre]
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange, Fin.cast_mk]
  exact if_congr Iff.rfl rfl rfl

theorem ccPre_zero {n : ℕ} (M : RowMate n) (d : Vertex n → ℝ) : ccPre M d 0 = none := by
  simp [ccPre]

/-! ### The free test -/

def freeBody : Stmt := seq (matchTest PU PV) (ifle T4 (op (.const NF 1)) .skip)

theorem freeBody_spec {n : ℕ} {M : RowMate n} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) {i J : ℕ} (hi : i < n) (hJ : J < n) (hU : σ.ptrs PU = i)
    (hV : σ.ptrs PV = J) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    {A : Matrix (Fin n) (Fin n) ℝ} (hok : ArcOK okR A M) (h1 : okR 1) :
    ∃ σ', Runs okR okP freeBody σ σ' (71 * n + 12) ∧
      Fr [T1, T2, T3, T4, NF] [Q1, C1, CC] [] σ σ' ∧
      σ'.regs NF = if M ⟨i, hi⟩ = some ⟨J, hJ⟩ then 1 else σ.regs NF := by
  have hMi : arr σ kMATE i = mateVal (M ⟨i, hi⟩) := hM ⟨i, hi⟩
  obtain ⟨σ1, r1, f1, e1⟩ := matchTest_spec (okR := okR) (okP := okP) (i := PU) (j := PV)
    (by decide) (by decide) hctx hU hV hi hP hPB hJ.le (fun k hk => hok.nat k (by omega))
    (by rw [hMi]; exact hok.diff _ J hJ.le) (by rw [hMi]; exact hok.sq _ J hJ.le)
  rw [hMi] at e1
  by_cases hm : M ⟨i, hi⟩ = some ⟨J, hJ⟩
  · have c : σ1.regs T4 ≤ 0 := by
      rw [e1, sq_le_zero_iff]; exact (mateVal_eq_iff _ ⟨J, hJ⟩).2 hm
    have r2 := Runs.const (okR := okR) (okP := okP) (d := NF) (σ := σ1) h1
    refine ⟨_, (Runs.seq r1 (Runs.ifleT (b := .skip) c r2)).mono (by omega),
      (f1.trans (Fr.setReg σ1 NF 1)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), by simp [hm]⟩
  · have c : ¬ σ1.regs T4 ≤ 0 := by
      rw [e1, sq_le_zero_iff]; exact fun h => hm ((mateVal_eq_iff _ ⟨J, hJ⟩).1 h)
    refine ⟨_, (Runs.seq r1 (Runs.ifleF (a := op (.const NF 1)) c Runs.skip)).mono (by omega),
      f1.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), by rw [if_neg hm, f1.regs _ (by decide)]⟩


def freeLoop : Stmt := seqs [op (.const NF 0), op (.pset PU 0), forUp PU PN freeBody]

theorem freeLoop_spec {n : ℕ} {M : RowMate n} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) {J : ℕ} (hJ : J < n) (hV : σ.ptrs PV = J) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    {A : Matrix (Fin n) (Fin n) ℝ} (hok : ArcOK okR A M) (h1 : okR 1) :
    ∃ σ', Runs okR okP freeLoop σ σ' (n * (71 * n + 15) + 3) ∧
      Fr [T1, T2, T3, T4, NF] [Q1, C1, CC, PU] [] σ σ' ∧
      σ'.regs NF = if colFree M ⟨J, hJ⟩ then 0 else 1 := by
  have r0 := Runs.const (okR := okR) (okP := okP) (d := NF) (σ := σ) hok.zero
  set σ0 : St := ⟨update σ.regs NF 0, σ.ptrs, σ.mem⟩
  have r0' := Runs.pset0 (okR := okR) (okP := okP) (i := PU) (σ := σ0) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ0.regs, update σ0.ptrs PU 0, σ0.mem⟩
  have f1 : Fr [NF] [PU] [] σ σ1 := (Fr.setReg σ NF 0).trans (Fr.setPtr σ0 PU 0)
  let Jv : ℕ → St → Prop := fun i x => Ctx n x ∧ Fr [T1, T2, T3, T4, NF] [Q1, C1, CC, PU] [] σ x ∧
    x.regs NF = if ∃ i' : Fin n, (i' : ℕ) < i ∧ M i' = some ⟨J, hJ⟩ then 1 else 0
  have hJ0 : Jv 0 σ1 := ⟨hctx.of_fr f1 (by decide) (by decide), f1.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    by simp [σ1, σ0]⟩
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PU)
    (hi := PN) (body := freeBody) 0 n (71 * n + 12) Jv
    (by
      intro i hi x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := freeBody_spec (okR := okR) (okP := okP) hc
        (hM.of_fr hf (by decide) (by simp)) hi hJ (by simpa using hxi)
        (by rw [hf.ptrs _ (by decide)]; exact hV) hP hPB hok h1
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PU _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PU _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      show x1.regs NF = _
      rw [e1, he]
      by_cases hm : M ⟨i, hi⟩ = some ⟨J, hJ⟩
      · rw [if_pos hm, if_pos ⟨⟨i, hi⟩, by simp, hm⟩]
      · rw [if_neg hm]
        congr 1
        apply propext; constructor
        · rintro ⟨i', h1, h2⟩; exact ⟨i', by omega, h2⟩
        · rintro ⟨i', h1, h2⟩
          refine ⟨i', ?_, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
          · exact h
          · exact absurd (show i' = ⟨i, hi⟩ from Fin.ext h) (fun e => hm (e ▸ h2)))
    σ1 hJ0 (by simp [σ1]) (by simp [σ1, σ0, update_of_ne (show PN ≠ PU by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seqs_cons r0 (Runs.seqs_cons r0' (Runs.seqs_cons hy Runs.seqs_nil))).mono
    (by nlinarith), fy, ?_⟩
  rw [ey]
  by_cases hf : colFree M ⟨J, hJ⟩
  · rw [if_pos hf, if_neg]; rintro ⟨i', -, h⟩; exact hf i' h
  · rw [if_neg hf, if_pos]; simp only [colFree, not_forall, not_not] at hf
    obtain ⟨i', h⟩ := hf; exact ⟨i', i'.2, h⟩

/-! ### Candidate update -/

def ChoRep {n : ℕ} (d : Vertex n → ℝ) (o : Option (Fin n)) (σ : St) : Prop :=
  match o with
  | none => σ.regs FOUND = 0
  | some b => σ.regs FOUND = 1 ∧ σ.ptrs BEST = b ∧ σ.regs BV = d (.inr b)

theorem ChoRep.of_fr {n : ℕ} {d : Vertex n → ℝ} {o : Option (Fin n)} {rs ps ks σ σ'}
    (h : ChoRep d o σ) (hf : Fr rs ps ks σ σ') (hr : FOUND ∉ rs ∧ BV ∉ rs) (hp : BEST ∉ ps) :
    ChoRep d o σ' := by
  cases o with
  | none => simp only [ChoRep] at h ⊢; rw [hf.regs _ hr.1, h]
  | some b =>
    simp only [ChoRep] at h ⊢
    exact ⟨by rw [hf.regs _ hr.1, h.1], by rw [hf.ptrs _ hp, h.2.1], by rw [hf.regs _ hr.2, h.2.2]⟩

def takeCode : Stmt := seqs [op (.const FOUND 1), loadArr BV kD W, op (.pcopy BEST PV)]

theorem takeCode_spec {n : ℕ} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hD : RepV kD d σ)
    {j : ℕ} (hj : j < n) (hV : σ.ptrs PV = j) (hW : σ.ptrs W = n + j) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h1 : okR 1) :
    ∃ σ', Runs okR okP takeCode σ σ' (134 * n + 6) ∧ Fr [FOUND, BV] [Q1, C1, BEST] [] σ σ' ∧
      ChoRep d (some ⟨j, hj⟩) σ' := by
  have r1 := Runs.const (okR := okR) (okP := okP) (d := FOUND) (σ := σ) h1
  set σ1 : St := ⟨update σ.regs FOUND 1, σ.ptrs, σ.mem⟩
  have f1 := Fr.setReg σ FOUND 1
  obtain ⟨σ2, r2, f2, e2⟩ := loadArr_spec (okR := okR) (okP := okP) (d := BV) (k := kD) (e := W)
    (by decide) (σ := σ1) (E := n + j) (by simpa [σ1] using hW) hctx.1 hP (by nlinarith)
  have r3 := Runs.pcopy (okR := okR) (okP := okP) (q := BEST) (q' := PV) (σ := σ2)
  have f3 := Fr.setPtr σ2 BEST (σ2.ptrs PV)
  refine ⟨_, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 Runs.seqs_nil))).mono
    (by nlinarith), ((f1.trans f2).trans f3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, ?_, ?_⟩
  · show σ2.regs FOUND = 1
    rw [f2.regs _ (by decide)]; simp [σ1]
  · simp [f2.ptrs _ (show PV ∉ [Q1, C1] by decide), σ1, hV]
  · show σ2.regs BV = _
    rw [e2]
    have := hD (.inr ⟨j, hj⟩); simp only [vidx] at this
    show σ1.mem _ = _; exact this


def candCode : Stmt :=
  seqs [op (.pcopy W PV), op (.pcopy CW PN), incLoop W CW, loadArr T6 kD W,
    ifle T6 .skip (ifle FOUND takeCode (seq (op (.sub T7 T6 BV)) (ifle T7 .skip takeCode)))]

theorem candCode_spec {n : ℕ} {M : RowMate n} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hD : RepV kD d σ) {j : ℕ} (hj : j < n) (hV : σ.ptrs PV = j)
    (hC : ChoRep d (ccPre M d j) σ) (hfree : colFree M ⟨j, hj⟩) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h1 : okR 1)
    (hdd : ∀ a b : Fin n, okR (d (.inr a) - d (.inr b))) :
    ∃ σ', Runs okR okP candCode σ σ' (400 * n + 50) ∧
      Fr [T6, T7, FOUND, BV] [W, CW, Q1, C1, BEST] [] σ σ' ∧
      ChoRep d (ccPre M d (j + 1)) σ' := by
  have r1 := Runs.pcopy (okR := okR) (okP := okP) (q := W) (q' := PV) (σ := σ)
  set σ1 : St := ⟨σ.regs, update σ.ptrs W (σ.ptrs PV), σ.mem⟩
  have r2 := Runs.pcopy (okR := okR) (okP := okP) (q := CW) (q' := PN) (σ := σ1)
  set σ2 : St := ⟨σ1.regs, update σ1.ptrs CW (σ1.ptrs PN), σ1.mem⟩
  have hW2 : σ2.ptrs W = j := by simp [σ2, σ1, hV]
  have hCW2 : σ2.ptrs CW = n := by simp [σ2, σ1, update_of_ne (show PN ≠ W by decide), hctx.2.2.1]
  have hZ2 : σ2.ptrs Z = 0 := by
    simp [σ2, σ1, update_of_ne (show Z ≠ W by decide), update_of_ne (show Z ≠ CW by decide), hctx.1]
  have r3 := incLoop_spec (okR := okR) (okP := okP) (q := W) (c := CW) (by decide) (by decide)
    (by decide) hCW2 hZ2 (fun m hm => ⟨okP_of hP (by rw [hW2]; omega) (by rw [hW2]; push_cast; nlinarith),
      okP_of hP (by push_cast; nlinarith) (by push_cast; nlinarith)⟩)
  set σ3 : St := ⟨σ2.regs, update (update σ2.ptrs W (σ2.ptrs W + n)) CW 0, σ2.mem⟩
  have f3 : Fr [] [W, CW] [] σ σ3 :=
    ((((Fr.setPtr σ W _).trans (Fr.setPtr σ1 CW _)).trans (Fr.setPtr σ2 W _)).trans
      (Fr.setPtr ⟨σ2.regs, update σ2.ptrs W (σ2.ptrs W + n), σ2.mem⟩ CW 0)).mono
      (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  have hctx3 := hctx.of_fr f3 (by decide) (by decide)
  have hW3 : σ3.ptrs W = n + j := by simp [σ3, hW2]; ring
  obtain ⟨σ4, r4, f4, e4⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := W)
    (by decide) hW3 hctx3.1 hP (by nlinarith)
  have f4' := f3.trans f4
  have hctx4 := hctx.of_fr f4' (by decide) (by decide)
  have hT6 : σ4.regs T6 = d (.inr ⟨j, hj⟩) := by
    rw [e4, f3.arr (by decide) (by simp)]; exact hD (.inr ⟨j, hj⟩)
  have hV4 : σ4.ptrs PV = j := by rw [f4'.ptrs _ (by decide)]; exact hV
  have hW4 : σ4.ptrs W = n + j := by rw [f4.ptrs _ (by decide)]; exact hW3
  have hD4 : RepV kD d σ4 := hD.of_fr f4' (by decide) (by simp)
  have hC4 : ChoRep d (ccPre M d j) σ4 := hC.of_fr f4' (by decide) (by decide)
  have tail : ∃ σ5, Runs okR okP (ifle T6 .skip (ifle FOUND takeCode
      (seq (op (.sub T7 T6 BV)) (ifle T7 .skip takeCode)))) σ4 σ5 (134 * n + 14) ∧
      Fr [T7, FOUND, BV] [Q1, C1, BEST] [] σ4 σ5 ∧ ChoRep d (ccPre M d (j + 1)) σ5 := by
    rw [ccPre_succ M d j hj]
    by_cases hpos : 0 < d (.inr ⟨j, hj⟩)
    · have c1 : ¬ σ4.regs T6 ≤ 0 := by rw [hT6]; exact not_le.2 hpos
      cases ho : ccPre M d j with
      | none =>
        rw [ho] at hC4
        have c2 : σ4.regs FOUND ≤ 0 := by simp only [ChoRep] at hC4; rw [hC4]
        obtain ⟨σ5, r5, f5, e5⟩ := takeCode_spec (okR := okR) (okP := okP) hctx4 hD4 hj hV4 hW4 hP hPB h1
        refine ⟨σ5, (Runs.ifleF c1 (Runs.ifleT c2 r5)).mono (by omega), f5.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
        rw [if_pos ⟨hfree, hpos, trivial⟩]; exact e5
      | some b =>
        rw [ho] at hC4
        simp only [ChoRep] at hC4
        have c2 : ¬ σ4.regs FOUND ≤ 0 := by rw [hC4.1]; norm_num
        have r6 := Runs.sub (okR := okR) (okP := okP) (d := T7) (i := T6) (j := BV) (σ := σ4)
          (by rw [hT6, hC4.2.2]; exact hdd _ _)
        set σ6 : St := ⟨update σ4.regs T7 (σ4.regs T6 - σ4.regs BV), σ4.ptrs, σ4.mem⟩
        have f6 := Fr.setReg σ4 T7 (σ4.regs T6 - σ4.regs BV)
        have hT7 : σ6.regs T7 = d (.inr ⟨j, hj⟩) - d (.inr b) := by simp [σ6, hT6, hC4.2.2]
        by_cases hlt : d (.inr b) < d (.inr ⟨j, hj⟩)
        · have c3 : ¬ σ6.regs T7 ≤ 0 := by rw [hT7]; linarith
          obtain ⟨σ5, r5, f5, e5⟩ := takeCode_spec (okR := okR) (okP := okP)
            (hctx4.of_fr f6 (by decide) (by decide)) (hD4.of_fr f6 (by decide) (by simp)) hj
            (by rw [f6.ptrs _ (by simp)]; exact hV4) (by rw [f6.ptrs _ (by simp)]; exact hW4) hP hPB h1
          refine ⟨σ5, (Runs.ifleF c1 (Runs.ifleF c2 (Runs.seq r6 (Runs.ifleF c3 r5)))).mono (by omega),
            (f6.trans f5).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
          rw [if_pos ⟨hfree, hpos, hlt⟩]; exact e5
        · have c3 : σ6.regs T7 ≤ 0 := by rw [hT7]; linarith
          refine ⟨σ6, (Runs.ifleF c1 (Runs.ifleF c2 (Runs.seq r6
            (Runs.ifleT (b := takeCode) c3 Runs.skip)))).mono (by omega), f6.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
          rw [if_neg (fun h => hlt h.2.2)]
          exact (show ChoRep d (some b) σ4 from hC4).of_fr f6 (by decide) (by decide)
    · have c1 : σ4.regs T6 ≤ 0 := by rw [hT6]; exact not_lt.1 hpos
      refine ⟨σ4, (Runs.ifleT (b := ifle FOUND takeCode (seq (op (.sub T7 T6 BV)) (ifle T7 .skip takeCode)))
        c1 Runs.skip).mono (by omega), (Fr.refl σ4).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      rw [if_neg (fun h => hpos h.2.1)]; exact hC4
  obtain ⟨σ5, r5, f5, e5⟩ := tail
  refine ⟨σ5, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 Runs.seqs_nil))))).mono (by nlinarith),
    (f4'.trans f5).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), e5⟩


def colBody : Stmt := seq freeLoop (ifle NF candCode .skip)

def rsCho : List ℕ := [T1, T2, T3, T4, NF, T6, T7, FOUND, BV]
def psCho : List ℕ := [Q1, C1, CC, PU, W, CW, BEST]

theorem colBody_spec {n : ℕ} {M : RowMate n} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) {j : ℕ} (hj : j < n) (hV : σ.ptrs PV = j)
    (hC : ChoRep d (ccPre M d j) σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) {A : Matrix (Fin n) (Fin n) ℝ}
    (hok : ArcOK okR A M) (h1 : okR 1) (hdd : ∀ a b : Fin n, okR (d (.inr a) - d (.inr b))) :
    ∃ σ', Runs okR okP colBody σ σ' (n * (71 * n + 15) + 400 * n + 60) ∧
      Fr rsCho psCho [] σ σ' ∧ ChoRep d (ccPre M d (j + 1)) σ' := by
  obtain ⟨σ1, r1, f1, e1⟩ := freeLoop_spec (okR := okR) (okP := okP) hctx hM hj hV hP hPB hok h1
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  have hC1 := hC.of_fr f1 (by decide) (by decide)
  by_cases hfree : colFree M ⟨j, hj⟩
  · have c : σ1.regs NF ≤ 0 := by rw [e1, if_pos hfree]
    obtain ⟨σ2, r2, f2, e2⟩ := candCode_spec (okR := okR) (okP := okP) hctx1
      (hD.of_fr f1 (by decide) (by simp)) hj (by rw [f1.ptrs _ (by decide)]; exact hV) hC1 hfree
      hP hPB h1 hdd
    exact ⟨σ2, (Runs.seq r1 (Runs.ifleT (b := .skip) c r2)).mono (by omega),
      (f1.trans f2).mono (by simp [rsCho]) (by simp [psCho]) (by simp), e2⟩
  · have c : ¬ σ1.regs NF ≤ 0 := by rw [e1, if_neg hfree]; norm_num
    refine ⟨σ1, (Runs.seq r1 (Runs.ifleF (a := candCode) c Runs.skip)).mono (by omega),
      f1.mono (by simp [rsCho]) (by simp [psCho]) (by simp), ?_⟩
    rw [ccPre_succ M d j hj, if_neg (fun h => hfree h.1)]; exact hC1

def chooseCode : Stmt := seqs [op (.const FOUND 0), op (.pset PV 0), forUp PV PN colBody]

def chooseCost (n : ℕ) : ℕ := n * (n * (71 * n + 15) + 400 * n + 63) + 3

theorem chooseCode_spec {n : ℕ} {M : RowMate n} {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) {A : Matrix (Fin n) (Fin n) ℝ}
    (hok : ArcOK okR A M) (h1 : okR 1) (hdd : ∀ a b : Fin n, okR (d (.inr a) - d (.inr b))) :
    ∃ σ', Runs okR okP chooseCode σ σ' (chooseCost n) ∧
      Fr rsCho (psCho ++ [PV]) [] σ σ' ∧ ChoRep d (chooseCol M d) σ' := by
  have r0 := Runs.const (okR := okR) (okP := okP) (d := FOUND) (σ := σ) hok.zero
  set σ0 : St := ⟨update σ.regs FOUND 0, σ.ptrs, σ.mem⟩
  have r0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ0) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ0.regs, update σ0.ptrs PV 0, σ0.mem⟩
  have f1 : Fr [FOUND] [PV] [] σ σ1 := (Fr.setReg σ FOUND 0).trans (Fr.setPtr σ0 PV 0)
  let Jv : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr rsCho (psCho ++ [PV]) [] σ x ∧
    ChoRep d (ccPre M d j) x
  have hJ0 : Jv 0 σ1 := ⟨hctx.of_fr f1 (by decide) (by decide),
    f1.mono (by simp [rsCho]) (by simp [psCho]) (by simp), by
      rw [ccPre_zero]; simp [ChoRep, σ1, σ0]⟩
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := PN) (body := colBody) 0 n (n * (71 * n + 15) + 400 * n + 60) Jv
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := colBody_spec (okR := okR) (okP := okP) hc
        (hM.of_fr hf (by decide) (by simp)) (hD.of_fr hf (by decide) (by simp)) hj
        (by simpa using hxi) he hP hPB hok h1 hdd
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PV _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PV _)).mono (by simp [rsCho]) (by simp [psCho]) (by simp),
        e1.of_fr (Fr.setPtr x1 PV _) (by decide) (by decide)⟩)
    σ1 hJ0 (by simp [σ1]) (by simp [σ1, σ0, update_of_ne (show PN ≠ PV by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seqs_cons r0 (Runs.seqs_cons r0' (Runs.seqs_cons hy Runs.seqs_nil))).mono
    (by unfold chooseCost; nlinarith), fy, ?_⟩
  rw [← ccPre_full]; exact ey

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_pred =====
section

/-!
RAMSCALE: `predRow A M d lev c` — the first tight predecessor row of column `c`.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}


abbrev GO : ℕ := 234
abbrev FR : ℕ := 235
abbrev CUR : ℕ := 240
abbrev ROW : ℕ := 241
abbrev WC : ℕ := 242
abbrev NP1 : ℕ := 243
abbrev LF : ℕ := 244

/-! ### Mirror -/

open Classical in
/-- The predicate of `predRow`. -/
noncomputable def prP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ)
    (lev : Vertex n → ℕ) (c : Fin n) : Fin n → Bool :=
  fun i => decide (M i ≠ some c ∧ 0 < A i c ∧
    d (.inl i) * A i c = d (.inr c) ∧ lev (.inl i) < lev (.inr c))

noncomputable def prPre {n : ℕ} (p : Fin n → Bool) (i : ℕ) : Option (Fin n) :=
  ((List.finRange n).take i).find? p

theorem prPre_full {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ)
    (lev : Vertex n → ℕ) (c : Fin n) : prPre (prP A M d lev c) n = predRow A M d lev c := by
  simp only [prPre, predRow, prP]
  rw [List.take_of_length_le (by simp)]
  congr 1

theorem prPre_zero {n : ℕ} (p : Fin n → Bool) : prPre p 0 = none := by simp [prPre]

theorem prPre_succ {n : ℕ} (p : Fin n → Bool) (i : ℕ) (hi : i < n) :
    prPre p (i + 1) = match prPre p i with
      | some r => some r
      | none => if p ⟨i, hi⟩ then some ⟨i, hi⟩ else none := by
  simp only [prPre]
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.find?_append]
  cases h : List.find? p (List.take i (List.finRange n)) with
  | some r => simp
  | none =>
    simp only [Option.none_or, List.getElem_finRange, Fin.cast_mk]
    by_cases hp : p ⟨i, hi⟩ <;> simp [List.find?_cons, hp]

theorem prP_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ)
    (lev : Vertex n → ℕ) (c i : Fin n) :
    prP A M d lev c i = true ↔ (M i ≠ some c ∧ 0 < A i c ∧
      d (.inl i) * A i c = d (.inr c) ∧ lev (.inl i) < lev (.inr c)) := by
  simp [prP]

def PrRep {n : ℕ} (o : Option (Fin n)) (σ : St) : Prop :=
  match o with
  | none => σ.regs FR = 0
  | some r => σ.regs FR = 1 ∧ σ.ptrs ROW = r

theorem PrRep.of_fr {n : ℕ} {o : Option (Fin n)} {rs ps ks σ σ'}
    (h : PrRep o σ) (hf : Fr rs ps ks σ σ') (hr : FR ∉ rs) (hp : ROW ∉ ps) : PrRep o σ' := by
  cases o with
  | none => simp only [PrRep] at h ⊢; rw [hf.regs _ hr, h]
  | some b =>
    simp only [PrRep] at h ⊢
    exact ⟨by rw [hf.regs _ hr, h.1], by rw [hf.ptrs _ hp, h.2]⟩

/-! ### Code -/

def setFound : Stmt := seq (op (.const FR 1)) (op (.pcopy ROW PU))
def t4Code : Stmt := seqs [loadArr T6 kLEV PU, loadArr T8 kLEV WC, op (.sub T9 T8 T6),
  ifle T9 .skip setFound]
def t3Code : Stmt := seqs [loadArr T6 kD PU, op (.mul T7 T6 T1), loadArr T8 kD WC,
  op (.sub T9 T7 T8), op (.mul T9 T9 T9), ifle T9 t4Code .skip]
def t2Code : Stmt := seqs [loadIn T1 PU CUR, ifle T1 .skip t3Code]
def testCode : Stmt := seqs [matchTest PU CUR, ifle T4 .skip t2Code]
def predBody : Stmt := ifle FR testCode .skip

def rsPr : List ℕ := [T1, T2, T3, T4, T6, T7, T8, T9, FR]
def psPr : List ℕ := [Q1, C1, CC, Q2, C2, C3, ROW]

/-- Value hypotheses of the predecessor search. -/
structure PredOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n)
    (d : Vertex n → ℝ) (lev : Vertex n → ℕ) : Prop where
  arc : ArcOK okR A M
  one : okR 1
  prod : ∀ i j : Fin n, okR (d (.inl i) * A i j)
  diff : ∀ i j : Fin n, okR (d (.inl i) * A i j - d (.inr j))
  sq : ∀ i j : Fin n, okR ((d (.inl i) * A i j - d (.inr j)) * (d (.inl i) * A i j - d (.inr j)))
  ldiff : ∀ i j : Fin n, okR ((lev (.inr j) : ℝ) - lev (.inl i))

theorem predBody_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {lev : Vertex n → ℕ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) (hL : RepV kLEV (fun x => (lev x : ℝ)) σ)
    {i : ℕ} (hi : i < n) (c : Fin n) (hU : σ.ptrs PU = i) (hC : σ.ptrs CUR = (c : ℕ))
    (hW : σ.ptrs WC = n + c) (hR : PrRep (prPre (prP A M d lev c) i) σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : PredOK okR A M d lev) :
    ∃ σ', Runs okR okP predBody σ σ' (5 * n ^ 2 + 600 * n + 100) ∧
      Fr rsPr psPr [] σ σ' ∧ PrRep (prPre (prP A M d lev c) (i + 1)) σ' := by
  rw [prPre_succ _ i hi]
  cases ho : prPre (prP A M d lev c) i with
  | some r =>
    rw [ho] at hR
    have c0 : ¬ σ.regs FR ≤ 0 := by simp only [PrRep] at hR; rw [hR.1]; norm_num
    exact ⟨σ, (Runs.ifleF (a := testCode) c0 Runs.skip).mono (by omega),
      (Fr.refl σ).mono (by simp) (by simp) (by simp), hR⟩
  | none =>
  rw [ho] at hR
  simp only [PrRep] at hR
  have c0 : σ.regs FR ≤ 0 := by rw [hR]
  have hn : 0 < n := by omega
  have hin : i * (4 * n + 5) ≤ 4 * (n * n) + 5 * n := by
    have := Nat.mul_le_mul_right (4 * n + 5) hi.le; nlinarith
  have hnn : 0 ≤ n * n := Nat.zero_le _
  have hcn := c.2
  have hin2 : i * n ≤ n * n := Nat.mul_le_mul_right _ hi.le
  have hPB2 : 64 * (n * n) + 256 * n + 256 ≤ PB := by nlinarith
  -- the matchTest
  have hMi : arr σ kMATE i = mateVal (M ⟨i, hi⟩) := hM ⟨i, hi⟩
  obtain ⟨σ1, r1, f1, e1⟩ := matchTest_spec (okR := okR) (okP := okP) (i := PU) (j := CUR)
    (by decide) (by decide) hctx hU hC hi hP hPB c.2.le (fun k hk => hok.arc.nat k (by omega))
    (by rw [hMi]; exact hok.arc.diff _ _ c.2.le) (by rw [hMi]; exact hok.arc.sq _ _ c.2.le)
  rw [hMi] at e1
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  have hFR1 : σ1.regs FR = 0 := by rw [f1.regs _ (by decide)]; exact hR
  -- generic finish when the predicate fails at some point
  have hfail : ∀ σ' (c' : ℕ), Runs okR okP predBody σ σ' c' → Fr rsPr psPr [] σ σ' →
      σ'.regs FR = 0 → prP A M d lev c ⟨i, hi⟩ = false → c' ≤ 5 * n ^ 2 + 600 * n + 100 →
      ∃ σ', Runs okR okP predBody σ σ' (5 * n ^ 2 + 600 * n + 100) ∧
        Fr rsPr psPr [] σ σ' ∧ PrRep (if prP A M d lev c ⟨i, hi⟩ = true then some ⟨i, hi⟩ else none) σ' :=
    fun σ' c' r f e hp hc => ⟨σ', r.mono hc, f, by rw [hp]; simpa [PrRep] using e⟩
  by_cases hm : M ⟨i, hi⟩ = some c
  · have c1 : σ1.regs T4 ≤ 0 := by rw [e1, sq_le_zero_iff]; exact (mateVal_eq_iff _ c).2 hm
    exact hfail σ1 _ (Runs.ifleT c0 (Runs.seqs_cons r1 (Runs.seqs_cons
      (Runs.ifleT (b := t2Code) c1 Runs.skip) Runs.seqs_nil)))
      (f1.mono (by simp [rsPr]) (by simp [psPr]) (by simp)) hFR1
      (by simp [prP, hm]) (by nlinarith)
  have c1 : ¬ σ1.regs T4 ≤ 0 := by
    rw [e1, sq_le_zero_iff]; exact fun h => hm ((mateVal_eq_iff _ c).1 h)
  -- load A i c
  obtain ⟨σ2, r2, f2, e2⟩ := loadIn_spec (okR := okR) (okP := okP) (d := T1) (i := PU) (j := CUR)
    (by decide) (by decide) hctx1.1 hctx1.2.2.1 (I := i) (J := c)
    (by rw [f1.ptrs _ (by decide)]; exact hU) (by rw [f1.ptrs _ (by decide)]; exact hC) hP
    (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hA2 : σ2.regs T1 = A ⟨i, hi⟩ c := by
    have : (0:ℤ) ≤ (i:ℤ) * n := by positivity
    rw [e2, f1.inp (by omega)]; exact hA ⟨i, hi⟩ c
  have f12 := f1.trans f2
  have hctx2 := hctx.of_fr f12 (by decide) (by decide)
  have hFR2 : σ2.regs FR = 0 := by rw [f12.regs _ (by decide)]; exact hR
  by_cases hApos : 0 < A ⟨i, hi⟩ c
  swap
  · have c2 : σ2.regs T1 ≤ 0 := by rw [hA2]; exact not_lt.1 hApos
    exact hfail σ2 _ (Runs.ifleT c0 (Runs.seqs_cons r1 (Runs.seqs_cons
      (Runs.ifleF c1 (Runs.seqs_cons r2 (Runs.seqs_cons (Runs.ifleT (b := t3Code) c2 Runs.skip)
        Runs.seqs_nil))) Runs.seqs_nil)))
      (f12.mono (by simp [rsPr]) (by simp [psPr]) (by simp)) hFR2
      (by simp [prP, hApos]) (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have c2 : ¬ σ2.regs T1 ≤ 0 := by rw [hA2]; exact not_le.2 hApos
  -- t3: tightness
  have hU2 : σ2.ptrs PU = i := by rw [f12.ptrs _ (by decide)]; exact hU
  have hW2 : σ2.ptrs WC = n + c := by rw [f12.ptrs _ (by decide)]; exact hW
  obtain ⟨σ3, r3, f3, e3⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := PU)
    (by decide) hU2 hctx2.1 hP (by nlinarith)
  have hT6 : σ3.regs T6 = d (.inl ⟨i, hi⟩) := by
    rw [e3, f12.arr (by decide) (by simp)]; exact hD (.inl ⟨i, hi⟩)
  have hT1' : σ3.regs T1 = A ⟨i, hi⟩ c := by rw [f3.regs _ (by decide)]; exact hA2
  have r4 := Runs.mul (okR := okR) (okP := okP) (d := T7) (i := T6) (j := T1) (σ := σ3)
    (by rw [hT6, hT1']; exact hok.prod _ _)
  set σ4 : St := ⟨update σ3.regs T7 (σ3.regs T6 * σ3.regs T1), σ3.ptrs, σ3.mem⟩
  have f4 := (f12.trans f3).trans (Fr.setReg σ3 T7 (σ3.regs T6 * σ3.regs T1))
  have hctx4 := hctx.of_fr f4 (by decide) (by decide)
  obtain ⟨σ5, r5, f5, e5⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T8) (k := kD) (e := WC)
    (by decide) (σ := σ4) (by rw [f4.ptrs _ (by decide)]; exact hW) hctx4.1 hP (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hT8 : σ5.regs T8 = d (.inr c) := by
    rw [e5, f4.arr (by decide) (by simp)]; exact hD (.inr c)
  have hT7 : σ5.regs T7 = d (.inl ⟨i, hi⟩) * A ⟨i, hi⟩ c := by
    rw [f5.regs _ (by decide)]; simp [σ4, hT6, hT1']
  have r6 := Runs.sub (okR := okR) (okP := okP) (d := T9) (i := T7) (j := T8) (σ := σ5)
    (by rw [hT7, hT8]; exact hok.diff _ _)
  set σ6 : St := ⟨update σ5.regs T9 (σ5.regs T7 - σ5.regs T8), σ5.ptrs, σ5.mem⟩
  have r7 := Runs.mul (okR := okR) (okP := okP) (d := T9) (i := T9) (j := T9) (σ := σ6)
    (by simp [σ6, hT7, hT8]; exact hok.sq _ _)
  set σ7 : St := ⟨update σ6.regs T9 (σ6.regs T9 * σ6.regs T9), σ6.ptrs, σ6.mem⟩
  have f7 := ((f4.trans f5).trans (Fr.setReg σ5 T9 (σ5.regs T7 - σ5.regs T8))).trans
    (Fr.setReg σ6 T9 (σ6.regs T9 * σ6.regs T9))
  have hT9 : σ7.regs T9 = (d (.inl ⟨i, hi⟩) * A ⟨i, hi⟩ c - d (.inr c)) *
      (d (.inl ⟨i, hi⟩) * A ⟨i, hi⟩ c - d (.inr c)) := by simp [σ7, σ6, hT7, hT8]
  have hFR7 : σ7.regs FR = 0 := by rw [f7.regs _ (by decide)]; exact hR
  have hpre3 := fun {σ' c'} (h : Runs okR okP (ifle T9 t4Code .skip) σ7 σ' c') =>
    Runs.ifleT (b := .skip) c0 (Runs.seqs_cons r1 (Runs.seqs_cons (Runs.ifleF (a := .skip) c1 (Runs.seqs_cons r2
      (Runs.seqs_cons (Runs.ifleF (a := .skip) c2 (Runs.seqs_cons r3 (Runs.seqs_cons r4 (Runs.seqs_cons r5
        (Runs.seqs_cons r6 (Runs.seqs_cons r7 (Runs.seqs_cons h Runs.seqs_nil)))))))
        Runs.seqs_nil))) Runs.seqs_nil))
  by_cases htight : d (.inl ⟨i, hi⟩) * A ⟨i, hi⟩ c = d (.inr c)
  swap
  · have c3 : ¬ σ7.regs T9 ≤ 0 := by rw [hT9, sq_le_zero_iff]; exact htight
    exact hfail σ7 _ (hpre3 (Runs.ifleF (a := t4Code) c3 Runs.skip))
      (f7.mono (by simp [rsPr]) (by simp [psPr]) (by simp)) hFR7
      (by simp [prP, htight]) (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have c3 : σ7.regs T9 ≤ 0 := by rw [hT9, sq_le_zero_iff]; exact htight
  have hctx7 := hctx.of_fr f7 (by decide) (by decide)
  -- t4: levels
  obtain ⟨σ8, r8, f8, e8⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kLEV) (e := PU)
    (by decide) (σ := σ7) (by rw [f7.ptrs _ (by decide)]; exact hU) hctx7.1 hP (by nlinarith)
  have hctx8 := hctx.of_fr (f7.trans f8) (by decide) (by decide)
  obtain ⟨σ9, r9, f9, e9⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T8) (k := kLEV) (e := WC)
    (by decide) (σ := σ8) (by rw [(f7.trans f8).ptrs _ (by decide)]; exact hW) hctx8.1 hP
    (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have hL8 : σ9.regs T6 = (lev (.inl ⟨i, hi⟩) : ℝ) := by
    rw [f9.regs _ (by decide), e8, f7.arr (by decide) (by simp)]; exact hL (.inl ⟨i, hi⟩)
  have hL9 : σ9.regs T8 = (lev (.inr c) : ℝ) := by
    rw [e9, (f7.trans f8).arr (by decide) (by simp)]; exact hL (.inr c)
  have r10 := Runs.sub (okR := okR) (okP := okP) (d := T9) (i := T8) (j := T6) (σ := σ9)
    (by rw [hL8, hL9]; exact hok.ldiff _ _)
  set σ10 : St := ⟨update σ9.regs T9 (σ9.regs T8 - σ9.regs T6), σ9.ptrs, σ9.mem⟩
  have f10 := ((f7.trans f8).trans f9).trans (Fr.setReg σ9 T9 (σ9.regs T8 - σ9.regs T6))
  have hT9' : σ10.regs T9 = (lev (.inr c) : ℝ) - lev (.inl ⟨i, hi⟩) := by simp [σ10, hL8, hL9]
  have hFR10 : σ10.regs FR = 0 := by rw [f10.regs _ (by decide)]; exact hR
  have hpre4 := fun {σ' c'} (h : Runs okR okP (ifle T9 .skip setFound) σ10 σ' c') =>
    hpre3 (Runs.ifleT (b := .skip) c3 (Runs.seqs_cons r8 (Runs.seqs_cons r9 (Runs.seqs_cons r10
      (Runs.seqs_cons h Runs.seqs_nil)))))
  by_cases hlev : lev (.inl ⟨i, hi⟩) < lev (.inr c)
  swap
  · have c4 : σ10.regs T9 ≤ 0 := by
      rw [hT9']; have : (lev (.inr c) : ℝ) ≤ lev (.inl ⟨i, hi⟩) := by exact_mod_cast not_lt.1 hlev
      linarith
    exact hfail σ10 _ (hpre4 (Runs.ifleT (b := setFound) c4 Runs.skip))
      (f10.mono (by simp [rsPr]) (by simp [psPr]) (by simp)) hFR10
      (by simp [prP, hlev]) (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
  have c4 : ¬ σ10.regs T9 ≤ 0 := by
    rw [hT9']; have : (lev (.inl ⟨i, hi⟩) : ℝ) < lev (.inr c) := by exact_mod_cast hlev
    linarith
  have r11 := Runs.const (okR := okR) (okP := okP) (d := FR) (c := 1) (σ := σ10) hok.one
  set σ11 : St := ⟨update σ10.regs FR 1, σ10.ptrs, σ10.mem⟩
  have r12 := Runs.pcopy (okR := okR) (okP := okP) (q := ROW) (q' := PU) (σ := σ11)
  have f12' := (f10.trans (Fr.setReg σ10 FR 1)).trans (Fr.setPtr σ11 ROW (σ11.ptrs PU))
  have hp : prP A M d lev c ⟨i, hi⟩ = true := (prP_iff _ _ _ _ _ _).2 ⟨hm, hApos, htight, hlev⟩
  refine ⟨_, (hpre4 (Runs.ifleF c4 (Runs.seq r11 r12))).mono (by (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))),
    f12'.mono (by simp [rsPr]) (by simp [psPr]) (by simp), ?_⟩
  rw [if_pos hp]
  refine ⟨by simp [σ11], ?_⟩
  simp only [update_self, σ11]
  rw [f10.ptrs _ (by decide)]; exact hU


def predLoop : Stmt := seqs [op (.const FR 0), op (.pset PU 0), forUp PU PN predBody]

def predCost (n : ℕ) : ℕ := n * (5 * n ^ 2 + 600 * n + 103) + 3

theorem predLoop_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {lev : Vertex n → ℕ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) (hL : RepV kLEV (fun x => (lev x : ℝ)) σ)
    (c : Fin n) (hC : σ.ptrs CUR = (c : ℕ)) (hW : σ.ptrs WC = n + c) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : PredOK okR A M d lev) :
    ∃ σ', Runs okR okP predLoop σ σ' (predCost n) ∧
      Fr rsPr (psPr ++ [PU]) [] σ σ' ∧ PrRep (predRow A M d lev c) σ' := by
  have r0 := Runs.const (okR := okR) (okP := okP) (d := FR) (σ := σ) hok.arc.zero
  set σ0 : St := ⟨update σ.regs FR 0, σ.ptrs, σ.mem⟩
  have r0' := Runs.pset0 (okR := okR) (okP := okP) (i := PU) (σ := σ0) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ0.regs, update σ0.ptrs PU 0, σ0.mem⟩
  have f1 : Fr [FR] [PU] [] σ σ1 := (Fr.setReg σ FR 0).trans (Fr.setPtr σ0 PU 0)
  let Jv : ℕ → St → Prop := fun i x => Ctx n x ∧ Fr rsPr (psPr ++ [PU]) [] σ x ∧
    PrRep (prPre (prP A M d lev c) i) x
  have hJ0 : Jv 0 σ1 := ⟨hctx.of_fr f1 (by decide) (by decide),
    f1.mono (by simp [rsPr]) (by simp [psPr]) (by simp), by
      rw [prPre_zero]; simp [PrRep, σ1, σ0]⟩
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PU)
    (hi := PN) (body := predBody) 0 n (5 * n ^ 2 + 600 * n + 100) Jv
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := predBody_spec (okR := okR) (okP := okP) hc (hA.of_fr hf)
        (hM.of_fr hf (by decide) (by simp)) (hD.of_fr hf (by decide) (by simp))
        (hL.of_fr hf (by decide) (by simp)) hj c (by simpa using hxi)
        (by rw [hf.ptrs _ (by decide)]; exact hC) (by rw [hf.ptrs _ (by decide)]; exact hW) he
        hP hPB hok
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PU _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PU _)).mono (by simp [rsPr]) (by simp [psPr]) (by simp),
        e1.of_fr (Fr.setPtr x1 PU _) (by decide) (by decide)⟩)
    σ1 hJ0 (by simp [σ1]) (by simp [σ1, σ0, update_of_ne (show PN ≠ PU by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seqs_cons r0 (Runs.seqs_cons r0' (Runs.seqs_cons hy Runs.seqs_nil))).mono
    (by unfold predCost; nlinarith), fy, ?_⟩
  rw [← prPre_full]; exact ey

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_walk =====
section

/-!
RAMSCALE: the augmenting walk `augment M (walk A M d lev (n+1) t)`; the new matching is built in
`OMATE` (the old one stays in `MATE`), then copied back.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem Runs.realToPtr' {r q tmp : ℕ} (h1 : r ≠ tmp) (h2 : r ≠ ONE) (h3 : tmp ≠ ONE) {σ : St}
    (N : ℕ) (hN : σ.regs r = N) (hone : σ.regs ONE = 1) (hR : ∀ k : ℕ, k ≤ N → okR k)
    (h1R : okR 1) (hP : ∀ k : ℕ, k ≤ N → okP k) :
    Runs okR okP (realToPtr r q tmp ONE) σ ⟨update σ.regs tmp 0, update σ.ptrs q N, σ.mem⟩
      (4 * N + 5) := fun hσ => by
  have := realToPtr_spec (q := q) h1 h2 h3 N hN hσ hR h1R hP
  rwa [show update σ.regs ONE 1 = σ.regs by rw [← hone]; exact update_eq_self _ _] at this

theorem augment_nil {n : ℕ} (M : RowMate n) : augment M [] = M := rfl
theorem augment_cons {n : ℕ} (M : RowMate n) (r c : Fin n) (W : List (Fin n × Fin n)) :
    augment M ((r, c) :: W) = augment (update M r (some c)) W := rfl

theorem RepMate.store {n : ℕ} {k : ℕ} {M : RowMate n} {σ σ' : St} (h : RepMate k M σ)
    (hk : k < 64) (r c : Fin n) (hm : σ'.mem = update σ.mem (addr k r) (c : ℕ)) :
    RepMate k (update M r (some c)) σ' := by
  intro i
  show σ'.mem _ = _
  rw [hm, arr_upd _ _ _ _ _ _ hk hk]
  by_cases hi : i = r
  · subst hi; simp [mateVal]
  · rw [if_neg (by simp [Fin.val_ne_of_ne hi]), update_of_ne hi]; exact h i

/-- Invariant of the walk loop after `k` steps (target `T`). -/
def WInv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ)
    (lev : Vertex n → ℕ) (T : RowMate n) (k : ℕ) (σ : St) : Prop :=
  (σ.regs GO = 1 ∧ ∃ c : Fin n, σ.ptrs CUR = c ∧ ∃ cur : RowMate n, RepMate kOMATE cur σ ∧
      augment cur (walk A M d lev (n + 1 - k) c) = T) ∨
    (σ.regs GO = 0 ∧ RepMate kOMATE T σ)

def foundCode : Stmt :=
  seqs [ptrToReal T1 CUR CC, storeArr kOMATE ROW T1, loadArr T2 kMATE ROW, op (.add T3 T2 ONE),
    ifle T3 (op (.const GO 0)) (realToPtr T2 CUR T5 ONE)]

def stepBody : Stmt :=
  seqs [op (.pcopy WC CUR), op (.pcopy CW PN), incLoop WC CW, predLoop,
    ifle FR (op (.const GO 0)) foundCode]

def stepCode : Stmt := ifle GO .skip stepBody

def rsW : List ℕ := rsPr ++ [GO, T5]
def psW : List ℕ := psPr ++ [PU, WC, CW, CUR]

/-- Value hypotheses of the walk. -/
structure WalkOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n)
    (d : Vertex n → ℝ) (lev : Vertex n → ℕ) : Prop where
  pred : PredOK okR A M d lev
  mate1 : ∀ i, okR (mateVal (M i) + 1)

def stepCost (n : ℕ) : ℕ := predCost n + 400 * n + 100

theorem stepCode_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {lev : Vertex n → ℕ} {T : RowMate n} {k : ℕ} (hk : k < n + 1) {σ : St}
    (hctx : Ctx n σ) (hA : Inp A σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) (hL : RepV kLEV (fun x => (lev x : ℝ)) σ)
    (hI : WInv A M d lev T k σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : WalkOK okR A M d lev) :
    ∃ σ', Runs okR okP stepCode σ σ' (stepCost n) ∧
      Fr rsW psW [kOMATE] σ σ' ∧ WInv A M d lev T (k + 1) σ' := by
  rcases hI with ⟨hgo, c, hc, cur, hcur, hT⟩ | ⟨hgo, hT⟩
  swap
  · exact ⟨σ, (Runs.ifleT (b := stepBody) (by rw [hgo]) Runs.skip).mono (by unfold stepCost; omega),
      (Fr.refl σ).mono (by simp) (by simp) (by simp), Or.inr ⟨hgo, hT⟩⟩
  have c0 : ¬ σ.regs GO ≤ 0 := by rw [hgo]; norm_num
  obtain ⟨hZ, hone, hn, h2n⟩ := hctx
  have hctx : Ctx n σ := ⟨hZ, hone, hn, h2n⟩
  have hcn := c.2
  -- WC := n + c
  have r1 := Runs.pcopy (okR := okR) (okP := okP) (q := WC) (q' := CUR) (σ := σ)
  set σ1 : St := ⟨σ.regs, update σ.ptrs WC (σ.ptrs CUR), σ.mem⟩
  have r2 := Runs.pcopy (okR := okR) (okP := okP) (q := CW) (q' := PN) (σ := σ1)
  set σ2 : St := ⟨σ1.regs, update σ1.ptrs CW (σ1.ptrs PN), σ1.mem⟩
  have hW2 : σ2.ptrs WC = c := by simp [σ2, σ1, hc]
  have hCW2 : σ2.ptrs CW = n := by simp [σ2, σ1, update_of_ne (show PN ≠ WC by decide), hn]
  have hZ2 : σ2.ptrs Z = 0 := by
    simp [σ2, σ1, update_of_ne (show Z ≠ WC by decide), update_of_ne (show Z ≠ CW by decide), hZ]
  have r3 := incLoop_spec (okR := okR) (okP := okP) (q := WC) (c := CW) (by decide) (by decide)
    (by decide) hCW2 hZ2 (fun m hm => ⟨okP_of hP (by rw [hW2]; omega) (by rw [hW2]; push_cast; nlinarith),
      okP_of hP (by push_cast; nlinarith) (by push_cast; nlinarith)⟩)
  set σ3 : St := ⟨σ2.regs, update (update σ2.ptrs WC (σ2.ptrs WC + n)) CW 0, σ2.mem⟩
  have f3 : Fr [] [WC, CW] [] σ σ3 :=
    ((((Fr.setPtr σ WC _).trans (Fr.setPtr σ1 CW _)).trans (Fr.setPtr σ2 WC _)).trans
      (Fr.setPtr ⟨σ2.regs, update σ2.ptrs WC (σ2.ptrs WC + n), σ2.mem⟩ CW 0)).mono
      (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  have hW3 : σ3.ptrs WC = n + c := by simp [σ3, hW2]; ring
  obtain ⟨σ4, r4, f4, e4⟩ := predLoop_spec (okR := okR) (okP := okP)
    (hctx.of_fr f3 (by decide) (by decide)) (hA.of_fr f3) (hM.of_fr f3 (by decide) (by simp))
    (hD.of_fr f3 (by decide) (by simp)) (hL.of_fr f3 (by decide) (by simp)) c
    (by rw [f3.ptrs _ (by decide)]; exact hc) hW3 hP hPB hok.pred
  have f4' := f3.trans f4
  have hctx4 := hctx.of_fr f4' (by decide) (by decide)
  have hcur4 : RepMate kOMATE cur σ4 := hcur.of_fr f4' (by decide) (by simp)
  have hC4 : σ4.ptrs CUR = c := by rw [f4'.ptrs _ (by decide)]; exact hc
  have hpre := fun {σ' c'} (h : Runs okR okP (ifle FR (op (.const GO 0)) foundCode) σ4 σ' c') =>
    Runs.ifleF (a := .skip) c0 (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3
      (Runs.seqs_cons r4 (Runs.seqs_cons h Runs.seqs_nil)))))
  have hfuel : n + 1 - k = (n - k) + 1 := by omega
  rw [hfuel] at hT
  cases hpr : predRow A M d lev c with
  | none =>
    rw [hpr] at e4
    simp only [PrRep] at e4
    have c1 : σ4.regs FR ≤ 0 := by rw [e4]
    have r5 := Runs.const (okR := okR) (okP := okP) (d := GO) (c := 0) (σ := σ4) hok.pred.arc.zero
    have f5 := f4'.trans (Fr.setReg σ4 GO 0)
    refine ⟨_, (hpre (Runs.ifleT (b := foundCode) c1 r5)).mono (by unfold stepCost; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))),
      f5.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by simp), Or.inr ⟨by simp, ?_⟩⟩
    have : walk A M d lev (n - k + 1) c = [] := by simp [walk, hpr]
    rw [this, augment_nil] at hT
    rw [← hT]; exact hcur4.of_fr (Fr.setReg σ4 GO 0) (by decide) (by simp)
  | some r =>
    rw [hpr] at e4
    simp only [PrRep] at e4
    have c1 : ¬ σ4.regs FR ≤ 0 := by rw [e4.1]; norm_num
    -- T1 := c
    have r5 := ptrToReal_spec (okR := okR) (okP := okP) (r := T1) (e := CUR) (c := CC) (by decide)
      (by decide) (σ := σ4) hC4 hctx4.1 hctx4.2.1 hP (by nlinarith)
      (fun j hj => hok.pred.arc.nat j (by omega))
    set σ5 : St := ⟨update σ4.regs T1 (c : ℕ), update σ4.ptrs CC 0, σ4.mem⟩
    have f5 : Fr [T1] [CC] [] σ4 σ5 := (Fr.setReg σ4 T1 _).trans (Fr.setPtr _ CC 0)
    have hctx5 := hctx4.of_fr f5 (by decide) (by decide)
    have hR5 : σ5.ptrs ROW = r := by rw [f5.ptrs _ (by decide)]; exact e4.2
    obtain ⟨σ6, r6, f6, e6⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kOMATE) (e := ROW)
      (r := T1) (by decide) hR5 hctx5.1 hP (by nlinarith [r.2])
    have hcur6 : RepMate kOMATE (update cur r (some c)) σ6 :=
      (hcur4.of_fr f5 (by decide) (by simp)).store (by decide) r c (by rw [e6]; simp [σ5])
    have f6' := f5.trans f6
    have hctx6 := hctx4.of_fr f6' (by decide) (by decide)
    obtain ⟨σ7, r7, f7, e7⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T2) (k := kMATE)
      (e := ROW) (by decide) (σ := σ6) (by rw [f6.ptrs _ (by decide)]; exact hR5) hctx6.1 hP
      (by nlinarith [r.2])
    have hT2 : σ7.regs T2 = mateVal (M r) := by
      rw [e7, (f4'.trans f6').arr (by decide) (by simp <;> decide)]; exact hM r
    have hctx7 := hctx6.of_fr f7 (by decide) (by decide)
    have r8 := Runs.add (okR := okR) (okP := okP) (d := T3) (i := T2) (j := ONE) (σ := σ7)
      (by rw [hT2, hctx7.2.1]; exact hok.mate1 r)
    set σ8 : St := ⟨update σ7.regs T3 (σ7.regs T2 + σ7.regs ONE), σ7.ptrs, σ7.mem⟩
    have f8 := ((f4'.trans f6').trans f7).trans (Fr.setReg σ7 T3 (σ7.regs T2 + σ7.regs ONE))
    have hT3 : σ8.regs T3 = mateVal (M r) + 1 := by simp [σ8, hT2, hctx7.2.1]
    have hcur8 : RepMate kOMATE (update cur r (some c)) σ8 :=
      hcur6.of_fr (f7.trans (Fr.setReg σ7 T3 _)) (by decide) (by simp)
    have hpre2 := fun {σ' c'} (h : Runs okR okP (ifle T3 (op (.const GO 0))
        (realToPtr T2 CUR T5 ONE)) σ8 σ' c') =>
      hpre (Runs.ifleF (a := op (.const GO 0)) c1 (Runs.seqs_cons r5 (Runs.seqs_cons r6
        (Runs.seqs_cons r7 (Runs.seqs_cons r8 (Runs.seqs_cons h Runs.seqs_nil))))))
    cases hmr : M r with
    | none =>
      have c2 : σ8.regs T3 ≤ 0 := by rw [hT3]; exact (mateVal_none_iff _).2 hmr
      have r9 := Runs.const (okR := okR) (okP := okP) (d := GO) (c := 0) (σ := σ8) hok.pred.arc.zero
      have hr2 := r.2
      have rr := (hpre2 (Runs.ifleT (b := realToPtr T2 CUR T5 ONE) c2 r9)).mono
        (c' := stepCost n) (by unfold stepCost; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith)))
      have ff : Fr rsW psW [kOMATE] σ ⟨update σ8.regs GO 0, σ8.ptrs, σ8.mem⟩ :=
        (f8.trans (Fr.setReg σ8 GO 0)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
      refine ⟨_, rr, ff, Or.inr ⟨by simp, ?_⟩⟩
      have : walk A M d lev (n - k + 1) c = [(r, c)] := by simp [walk, hpr, hmr]
      rw [this, augment_cons, augment_nil] at hT
      rw [← hT]; exact hcur8.of_fr (Fr.setReg σ8 GO 0) (by decide) (by simp)
    | some c' =>
      have c2 : ¬ σ8.regs T3 ≤ 0 := by
        rw [hT3]; exact fun h => by simp [(mateVal_none_iff _).1 h] at hmr
      have hT2' : σ8.regs T2 = (c' : ℕ) := by simp [σ8, hT2, hmr, mateVal]
      have r9 := Runs.realToPtr' (okR := okR) (okP := okP) (r := T2) (q := CUR) (tmp := T5)
        (by decide) (by decide) (by decide) (σ := σ8) (c' : ℕ) hT2'
        (by show update σ7.regs T3 (σ7.regs T2 + σ7.regs ONE) ONE = 1
            rw [update_of_ne (by decide)]; exact hctx7.2.1)
        (fun j hj => hok.pred.arc.nat j (by omega)) hok.pred.one
        (fun j hj => okP_of hP (by omega) (by push_cast; nlinarith [c'.2]))
      set σ9 : St := ⟨update σ8.regs T5 0, update σ8.ptrs CUR (c' : ℕ), σ8.mem⟩
      have f9 : Fr [T5] [CUR] [] σ8 σ9 := (Fr.setReg σ8 T5 0).trans (Fr.setPtr _ CUR _)
      refine ⟨σ9, (hpre2 (Runs.ifleF (a := op (.const GO 0)) c2 r9)).mono
        (by have := r.2; have := c'.2; unfold stepCost; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))),
        (f8.trans f9).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by simp),
        Or.inl ⟨?_, c', by simp [σ9], update cur r (some c), hcur8.of_fr f9 (by decide) (by simp), ?_⟩⟩
      · rw [f9.regs _ (by decide), show σ8.regs GO = σ.regs GO by
          rw [f8.regs _ (by simp [rsPr])]]; exact hgo
      · have : walk A M d lev (n - k + 1) c = (r, c) :: walk A M d lev (n - k) c' := by
          simp [walk, hpr, hmr]
        rw [this, augment_cons] at hT
        rw [show n + 1 - (k + 1) = n - k by omega]; exact hT


theorem WInv.done {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {d : Vertex n → ℝ}
    {lev : Vertex n → ℕ} {T : RowMate n} {σ : St} (h : WInv A M d lev T (n + 1) σ) :
    RepMate kOMATE T σ := by
  rcases h with ⟨-, c, -, cur, hcur, hT⟩ | ⟨-, hT⟩
  · rw [show n + 1 - (n + 1) = 0 by omega] at hT
    simp only [walk, augment_nil] at hT; rw [← hT]; exact hcur
  · exact hT

theorem WInv.of_fr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {d : Vertex n → ℝ}
    {lev : Vertex n → ℕ} {T : RowMate n} {k : ℕ} {rs ps ks σ σ'} (h : WInv A M d lev T k σ)
    (hf : Fr rs ps ks σ σ') (hr : GO ∉ rs) (hp : CUR ∉ ps) (hks : ∀ k' ∈ ks, k' < 64 ∧ k' ≠ kOMATE) :
    WInv A M d lev T k σ' := by
  rcases h with ⟨h1, c, hc, cur, hcur, hT⟩ | ⟨h1, hT⟩
  · exact Or.inl ⟨by rw [hf.regs _ hr, h1], c, by rw [hf.ptrs _ hp, hc], cur,
      hcur.of_fr hf (by decide) hks, hT⟩
  · exact Or.inr ⟨by rw [hf.regs _ hr, h1], hT.of_fr hf (by decide) hks⟩

def walkCode : Stmt :=
  seqs [copyLoop kMATE kOMATE, op (.const GO 1), op (.pcopy CUR BEST), op (.pcopy NP1 PN),
    op (.pinc NP1), op (.pset LF 0), forUp LF NP1 stepCode, copyLoop kOMATE kMATE]

def walkCost (n : ℕ) : ℕ := 2 * (2 * n * (268 * n + 11) + 2) + (n + 1) * (stepCost n + 3) + 10

def rsWalk : List ℕ := rsW ++ [T6]
def psWalk : List ℕ := psW ++ [PV, NP1, LF]

theorem walkCode_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {lev : Vertex n → ℕ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD d σ) (hL : RepV kLEV (fun x => (lev x : ℝ)) σ)
    (t : Fin n) (hB : σ.ptrs BEST = t) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : WalkOK okR A M d lev) :
    ∃ σ', Runs okR okP walkCode σ σ' (walkCost n) ∧
      Fr rsWalk psWalk [kOMATE, kMATE] σ σ' ∧
      RepMate kMATE (augment M (walk A M d lev (n + 1) t)) σ' := by
  have htn := t.2
  obtain ⟨σ1, r1, f1, e1⟩ := copyLoop_spec (okR := okR) (okP := okP) (src := kMATE) (dst := kOMATE)
    (by decide) (by decide) (by decide) hctx hP hPB
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  have hO1 : RepMate kOMATE M σ1 := fun i => by
    rw [e1, if_pos (by omega)]; exact hM i
  have r2 := Runs.const (okR := okR) (okP := okP) (d := GO) (c := 1) (σ := σ1) hok.pred.one
  set σ2 : St := ⟨update σ1.regs GO 1, σ1.ptrs, σ1.mem⟩
  have r3 := Runs.pcopy (okR := okR) (okP := okP) (q := CUR) (q' := BEST) (σ := σ2)
  set σ3 : St := ⟨σ2.regs, update σ2.ptrs CUR (σ2.ptrs BEST), σ2.mem⟩
  have r4 := Runs.pcopy (okR := okR) (okP := okP) (q := NP1) (q' := PN) (σ := σ3)
  set σ4 : St := ⟨σ3.regs, update σ3.ptrs NP1 (σ3.ptrs PN), σ3.mem⟩
  have hN4 : σ4.ptrs NP1 = n := by
    simp [σ4, σ3, σ2, update_of_ne (show PN ≠ CUR by decide), f1.ptrs PN (by decide), hctx.2.2.1]
  have r5 := Runs.pinc (okR := okR) (okP := okP) (q := NP1) (σ := σ4)
    (okP_of hP (by rw [hN4]; omega) (by rw [hN4]; push_cast; nlinarith))
  set σ5 : St := ⟨σ4.regs, update σ4.ptrs NP1 (σ4.ptrs NP1 + 1), σ4.mem⟩
  have r6 := Runs.pset0 (okR := okR) (okP := okP) (i := LF) (σ := σ5) (okP_of hP (by omega) (by omega))
  set σ6 : St := ⟨σ5.regs, update σ5.ptrs LF 0, σ5.mem⟩
  have f6 : Fr [GO] [CUR, NP1, LF] [] σ1 σ6 :=
    (((((Fr.setReg σ1 GO 1).trans (Fr.setPtr σ2 CUR _)).trans (Fr.setPtr σ3 NP1 _)).trans
      (Fr.setPtr σ4 NP1 _)).trans (Fr.setPtr σ5 LF 0)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  have hctx6 := hctx1.of_fr f6 (by decide) (by decide)
  have hN6 : σ6.ptrs NP1 = n + 1 := by
    simp [σ6, σ5, update_of_ne (show NP1 ≠ LF by decide), hN4]
  have hW6 : WInv A M d lev (augment M (walk A M d lev (n + 1) t)) 0 σ6 := by
    refine Or.inl ⟨by simp [σ6, σ5, σ4, σ3, σ2], t, ?_, M, hO1.of_fr f6 (by decide) (by simp), by simp⟩
    simp [σ6, σ5, σ4, σ3, σ2, update_of_ne (show CUR ≠ LF by decide),
      update_of_ne (show CUR ≠ NP1 by decide), f1.ptrs BEST (by decide), hB]
  let f16 := f1.trans f6
  let Jv : ℕ → St → Prop := fun k x => Ctx n x ∧ Fr rsW (psW ++ [LF]) [kOMATE] σ6 x ∧
    WInv A M d lev (augment M (walk A M d lev (n + 1) t)) k x
  obtain ⟨y, hy, ⟨hcy, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := LF)
    (hi := NP1) (body := stepCode) 0 (n + 1) (stepCost n) Jv
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      have hff := f16.trans hf
      obtain ⟨x1, r1, f1, e1⟩ := stepCode_spec (okR := okR) (okP := okP) hj hc (hA.of_fr hff)
        (hM.of_fr hff (by decide) (by simp <;> decide)) (hD.of_fr hff (by decide) (by simp <;> decide))
        (hL.of_fr hff (by decide) (by simp <;> decide)) he hP hPB hok
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 LF _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 LF _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
        e1.of_fr (Fr.setPtr x1 LF _) (by decide) (by decide) (by simp)⟩)
    σ6 ⟨hctx6, (Fr.refl σ6).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), hW6⟩ (by simp [σ6])
    (by rw [hN6]; push_cast; ring)
  have hT := ey.done
  obtain ⟨σ7, r7, f7, e7⟩ := copyLoop_spec (okR := okR) (okP := okP) (src := kOMATE) (dst := kMATE)
    (by decide) (by decide) (by decide) hcy hP hPB
  refine ⟨σ7, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 (Runs.seqs_cons r6 (Runs.seqs_cons hy (Runs.seqs_cons r7
    Runs.seqs_nil)))))))).mono (by unfold walkCost; (first | linarith | (simp only [DetPermanentApprox.RAM.SC.kD, DetPermanentApprox.RAM.SC.kND, DetPermanentApprox.RAM.SC.kLEV, DetPermanentApprox.RAM.SC.kMATE, DetPermanentApprox.RAM.SC.kOMATE, DetPermanentApprox.RAM.SC.kX, DetPermanentApprox.RAM.SC.kY, DetPermanentApprox.RAM.SC.kC, sq]; linarith))),
    (((f16.trans fy).trans f7)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun i => ?_⟩
  rw [e7, if_pos (by omega)]; exact hT i

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_ssp =====
section

/-!
RAMSCALE: one phase (`phase A M`) and the successive-shortest-path loop (`ssp A`).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

abbrev OK : ℕ := 236
abbrev PH : ℕ := 245

/-- `Option` matching encoded by the flag `OK` and the array `MATE`. -/
def SRep {n : ℕ} (o : Option (RowMate n)) (σ : St) : Prop :=
  match o with
  | none => σ.regs OK = 0
  | some M => σ.regs OK = 1 ∧ RepMate kMATE M σ

theorem phaseBF_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) :
    phaseBF A M = bfSt false A M (2 * n) := rfl

/-- Value hypotheses of one phase from `M`. -/
structure PhaseOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Prop where
  bf : ∀ k < 2 * n, BFOK okR A M false k (bfSt false A M k)
  walk : WalkOK okR A M (phaseBF A M).1 (phaseBF A M).2
  dd : ∀ a b : Fin n, okR ((phaseBF A M).1 (.inr a) - (phaseBF A M).1 (.inr b))

def phaseCode : Stmt := seqs [bfCode false, chooseCode, ifle FOUND (op (.const OK 0)) walkCode]

def phaseCost (n : ℕ) : ℕ := bfCost n + chooseCost n + walkCost n + 5

def rsPh : List ℕ := rsRound ++ rsCho ++ rsWalk ++ [OK]
def psPh : List ℕ := psRound ++ [LK] ++ psCho ++ [PV] ++ psWalk

theorem phaseCode_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n} {σ : St}
    (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ) (hOK : σ.regs OK = 1) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : PhaseOK okR A M) :
    ∃ σ', Runs okR okP phaseCode σ σ' (phaseCost n) ∧
      Fr rsPh psPh [kD, kND, kLEV, kOMATE, kMATE] σ σ' ∧ SRep (phase A M) σ' := by
  have hw := hok.walk
  obtain ⟨σ1, r1, f1, d1, l1⟩ := bfCode_spec (okR := okR) (okP := okP) false hctx hA hM hP hPB
    hw.pred.arc.zero hw.mate1 hok.bf
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := chooseCode_spec (okR := okR) (okP := okP) hctx1
    (hM.of_fr f1 (by decide) (by simp <;> decide)) d1 hP hPB hw.pred.arc hw.pred.one hok.dd
  have f12 := f1.trans f2
  have hctx2 := hctx.of_fr f12 (by decide) (by decide)
  simp only [phase]
  rw [← phaseBF_eq] at e2
  cases hc : chooseCol M (phaseBF A M).1 with
  | none =>
    rw [hc] at e2; simp only [ChoRep] at e2
    have c0 : σ2.regs FOUND ≤ 0 := by rw [e2]
    have r3 := Runs.const (okR := okR) (okP := okP) (d := OK) (c := 0) (σ := σ2) hw.pred.arc.zero
    refine ⟨_, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
      (Runs.ifleT (b := walkCode) c0 r3) Runs.seqs_nil))).mono (by unfold phaseCost; omega),
      (f12.trans (Fr.setReg σ2 OK 0)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), by simp [SRep]⟩
  | some t =>
    rw [hc] at e2; simp only [ChoRep] at e2
    have c0 : ¬ σ2.regs FOUND ≤ 0 := by rw [e2.1]; norm_num
    obtain ⟨σ3, r3, f3, e3⟩ := walkCode_spec (okR := okR) (okP := okP) hctx2 (hA.of_fr f12)
      (hM.of_fr f12 (by decide) (by simp <;> decide)) (d1.of_fr f2 (by decide) (by simp))
      (l1.of_fr f2 (by decide) (by simp)) t e2.2.1 hP hPB hw
    refine ⟨σ3, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
      (Runs.ifleF (a := op (.const OK 0)) c0 r3) Runs.seqs_nil))).mono (by unfold phaseCost; omega),
      (f12.trans f3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, e3⟩
    rw [(f12.trans f3).regs _ (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))]; exact hOK


theorem SRep.of_fr {n : ℕ} {o : Option (RowMate n)} {rs ps ks σ σ'} (h : SRep o σ)
    (hf : Fr rs ps ks σ σ') (hr : OK ∉ rs) (hks : ∀ k' ∈ ks, k' < 64 ∧ k' ≠ kMATE) : SRep o σ' := by
  cases o with
  | none => simp only [SRep] at h ⊢; rw [hf.regs _ hr, h]
  | some M =>
    simp only [SRep] at h ⊢
    exact ⟨by rw [hf.regs _ hr, h.1], h.2.of_fr hf (by decide) hks⟩

/-! ### Mirror: `sspLoop` as an iteration -/

theorem sspLoop_succ' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (M : RowMate n) :
    sspLoop A (k + 1) M = (sspLoop A k M).bind (phase A) := by
  induction k generalizing M with
  | zero => simp [sspLoop]
  | succ k ih =>
    show (phase A M).bind (sspLoop A (k + 1)) = ((phase A M).bind (sspLoop A k)).bind (phase A)
    rw [Option.bind_assoc]; congr 1; funext M'; exact ih M'

noncomputable def sspIt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Option (RowMate n)
  | 0 => some (fun _ => none)
  | k + 1 => (sspIt A k).bind (phase A)

theorem sspIt_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    sspIt A k = sspLoop A k (fun _ => none) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sspLoop_succ', ← ih]; rfl

/-! ### Code -/

def mateInit : Stmt :=
  seqs [op (.const T1 (-1)), op (.pset PV 0), forUp PV P2N (storeArr kMATE PV T1)]

theorem mateInit_spec {n : ℕ} {σ : St} (hctx : Ctx n σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hm1 : okR (-1)) :
    ∃ σ', Runs okR okP mateInit σ σ' (2 * n * (134 * n + 7) + 3) ∧
      Fr [T1] [Q1, C1, PV] [kMATE] σ σ' ∧ RepMate kMATE (fun _ : Fin n => none) σ' := by
  have r0 := Runs.const (okR := okR) (okP := okP) (d := T1) (σ := σ) hm1
  set σ0 : St := ⟨update σ.regs T1 (-1), σ.ptrs, σ.mem⟩
  have r0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ0) (okP_of hP (by omega) (by omega))
  set σ1 : St := ⟨σ0.regs, update σ0.ptrs PV 0, σ0.mem⟩
  have f1 : Fr [T1] [PV] [] σ σ1 := (Fr.setReg σ T1 _).trans (Fr.setPtr σ0 PV 0)
  let Jv : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr [] [Q1, C1, PV] [kMATE] σ1 x ∧
    ∀ i : ℕ, i < j → arr x kMATE i = -1
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := P2N) (body := storeArr kMATE PV T1) 0 (2 * n) (134 * n + 4) Jv
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kMATE) (e := PV)
        (r := T1) (by decide) (E := j) (by simpa using hxi) hc.1 hP (by nlinarith)
      refine ⟨x1, r1.mono (by omega), by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PV _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PV _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun i hi => ?_⟩
      show x1.mem (addr kMATE i) = _
      rw [e1, arr_upd _ _ _ _ _ _ (by decide) (by decide)]
      by_cases hij : i = j
      · rw [if_pos ⟨rfl, hij⟩, hf.regs _ (by decide)]; simp [σ1, σ0]
      · rw [if_neg (by omega)]; exact he i (by omega))
    σ1 ⟨hctx.of_fr f1 (by decide) (by decide), (Fr.refl σ1).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩ (by simp [σ1])
    (by simp [σ1, σ0, update_of_ne (show P2N ≠ PV by decide), hctx.2.2.2])
  refine ⟨y, (Runs.seqs_cons r0 (Runs.seqs_cons r0' (Runs.seqs_cons hy Runs.seqs_nil))).mono
    (by nlinarith), (f1.trans fy).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun i => ?_⟩
  rw [ey i (by omega)]; rfl

def sspCode : Stmt :=
  seqs [mateInit, op (.const OK 1), op (.pset PH 0), forUp PH PN (ifle OK .skip phaseCode)]

def sspCost (n : ℕ) : ℕ := 2 * n * (134 * n + 7) + 3 + n * (phaseCost n + 5) + 3

def rsSsp : List ℕ := rsPh ++ [T1]
def psSsp : List ℕ := psPh ++ [PV, PH]

theorem sspCode_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {σ : St}
    (hctx : Ctx n σ) (hA : Inp A σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hm1 : okR (-1)) (h1 : okR 1)
    (hok : ∀ M : RowMate n, PhaseOK okR A M) :
    ∃ σ', Runs okR okP sspCode σ σ' (sspCost n) ∧
      Fr rsSsp psSsp [kD, kND, kLEV, kOMATE, kMATE] σ σ' ∧ SRep (ssp A) σ' := by
  obtain ⟨σ1, r1, f1, e1⟩ := mateInit_spec (okR := okR) (okP := okP) hctx hP hPB hm1
  have r2 := Runs.const (okR := okR) (okP := okP) (d := OK) (c := 1) (σ := σ1) h1
  set σ2 : St := ⟨update σ1.regs OK 1, σ1.ptrs, σ1.mem⟩
  have r3 := Runs.pset0 (okR := okR) (okP := okP) (i := PH) (σ := σ2) (okP_of hP (by omega) (by omega))
  set σ3 : St := ⟨σ2.regs, update σ2.ptrs PH 0, σ2.mem⟩
  have f3 : Fr [T1, OK] [Q1, C1, PV, PH] [kMATE] σ σ3 :=
    ((f1.trans (Fr.setReg σ1 OK 1)).trans (Fr.setPtr σ2 PH 0)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
  have hctx3 := hctx.of_fr f3 (by decide) (by decide)
  let Jv : ℕ → St → Prop := fun k x => Ctx n x ∧ Fr rsPh (psPh ++ [PH]) [kD, kND, kLEV, kOMATE, kMATE] σ3 x ∧
    SRep (sspIt A k) x
  have hJ0 : Jv 0 σ3 := ⟨hctx3, (Fr.refl σ3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), by
    refine ⟨by simp [σ3, σ2], ?_⟩
    exact e1.of_fr ((Fr.setReg σ1 OK 1).trans (Fr.setPtr σ2 PH 0)) (by decide) (by simp)⟩
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PH)
    (hi := PN) (body := ifle OK .skip phaseCode) 0 n (phaseCost n + 2) Jv
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      have hfx := f3.trans hf
      cases ho : sspIt A j with
      | none =>
        rw [ho] at he; simp only [SRep] at he
        refine ⟨x, (Runs.ifleT (b := phaseCode) (by rw [he]) Runs.skip).mono (by omega), hxi, hxh,
          okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
        refine ⟨hc.of_fr (Fr.setPtr x PH _) (by decide) (by decide),
          (hf.trans (Fr.setPtr x PH _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
        show SRep ((sspIt A j).bind (phase A)) _
        rw [ho]; simp only [Option.bind_none, SRep]; exact he
      | some M =>
        rw [ho] at he; simp only [SRep] at he
        have c0 : ¬ x.regs OK ≤ 0 := by rw [he.1]; norm_num
        obtain ⟨x1, r1, f1, e1⟩ := phaseCode_spec (okR := okR) (okP := okP) hc (hA.of_fr hfx) he.2
          he.1 hP hPB (hok M)
        refine ⟨x1, (Runs.ifleF (a := .skip) c0 r1), by rw [f1.ptrs _ (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))]; exact hxi,
          by rw [f1.ptrs _ (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
        refine ⟨(hc.of_fr f1 (by decide) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))).of_fr (Fr.setPtr x1 PH _) (by decide) (by decide),
          ((hf.trans f1).trans (Fr.setPtr x1 PH _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
        show SRep ((sspIt A j).bind (phase A)) _
        rw [ho, Option.bind_some]
        exact e1.of_fr (Fr.setPtr x1 PH _) (by decide) (by simp))
    σ3 hJ0 (by simp [σ3])
    (by simp [σ3, σ2, update_of_ne (show PN ≠ PH by decide), f1.ptrs PN (by decide), hctx.2.2.1])
  refine ⟨y, (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons hy
    Runs.seqs_nil)))).mono (by unfold sspCost; nlinarith), (f3.trans fy).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
  rw [ssp, ← sspIt_eq]; exact ey

end SC
end DetPermanentApprox.RAM

end


