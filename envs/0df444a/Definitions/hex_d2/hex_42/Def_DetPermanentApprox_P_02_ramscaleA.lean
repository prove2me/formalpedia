-- Prove2me | Definitions.hex_d2.hex_42.Def_DetPermanentApprox_P_02_ramscaleA
-- name    : DetPermanentApprox_P_02_ramscaleA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:19:09.938173+00:00
-- url     : https://prove2.me/theorems/d242645d-1124-515e-a760-bc15894720e7
-- title:
--   Phase A on the real RAM, part 1: layout, frames, arcs, Bellman–Ford rounds
-- statement:
--   Structured real-RAM programs for phase A with verified specifications: array layout (entry $e$ of array $k$ at address $-(2+k)-64e$), frame conditions, random access helpers, the residual arc weight computation, and one synchronous Bellman–Ford round, each with an exact cost bound and the values it writes.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_a8.hex_3b.Def_DetPermanentApprox_RAM_Macros
import Mathlib
import Definitions.hex_1d.hex_8c.Def_DetPermanentApprox_Alg_Scale

-- ===== Sol_RAMSCALE_base =====
section

/-!
RAMSCALE base layer: a `Runs` judgement (execution under `RegBound okR okP` with a cost bound,
assuming the bound holds initially), per-instruction rules, control-flow rules, the RAMPLAN
array layout, and small generic macros.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- `s` runs from `σ` to `σ'` in at most `c` steps, every visited state satisfying the
componentwise bound, provided the initial state does. -/
def Runs (okR : ℝ → Prop) (okP : ℤ → Prop) (s : Stmt) (σ σ' : St) (c : ℕ) : Prop :=
  RegBound okR okP σ → ∃ t, Exec (RegBound okR okP) s σ σ' t ∧ t ≤ c

theorem Runs.exec {s σ σ' c} (h : Runs okR okP s σ σ' c) (hσ : RegBound okR okP σ) :
    ∃ t, Exec (RegBound okR okP) s σ σ' t ∧ t ≤ c := h hσ

theorem Runs.finish {s σ σ' c} (h : Runs okR okP s σ σ' c) (hσ : RegBound okR okP σ) :
    RegBound okR okP σ' := by
  obtain ⟨t, e, -⟩ := h hσ; exact e.finish

theorem Runs.seq {a b σ σ₁ σ₂ c₁ c₂} (h₁ : Runs okR okP a σ σ₁ c₁)
    (h₂ : Runs okR okP b σ₁ σ₂ c₂) : Runs okR okP (.seq a b) σ σ₂ (c₁ + c₂) := by
  intro hσ
  obtain ⟨t₁, e₁, ht₁⟩ := h₁ hσ
  obtain ⟨t₂, e₂, ht₂⟩ := h₂ e₁.finish
  exact ⟨t₁ + t₂, .seq e₁ e₂, by omega⟩

theorem Runs.mono {s σ σ' c c'} (h : Runs okR okP s σ σ' c) (hc : c ≤ c') :
    Runs okR okP s σ σ' c' := fun hσ => by
  obtain ⟨t, e, ht⟩ := h hσ; exact ⟨t, e, by omega⟩

theorem Runs.of_eq {s σ σ' σ'' c} (h : Runs okR okP s σ σ' c) (he : σ' = σ'') :
    Runs okR okP s σ σ'' c := he ▸ h

theorem Runs.skip {σ} : Runs okR okP .skip σ σ 0 := fun hσ => ⟨0, .skip hσ, le_rfl⟩

theorem Runs.seqs_nil {σ} : Runs okR okP (seqs []) σ σ 0 := Runs.skip

theorem Runs.seqs_cons {s l σ σ₁ σ₂ c₁ c₂} (h₁ : Runs okR okP s σ σ₁ c₁)
    (h₂ : Runs okR okP (seqs l) σ₁ σ₂ c₂) : Runs okR okP (seqs (s :: l)) σ σ₂ (c₁ + c₂) :=
  Runs.seq h₁ h₂

/-! ### Instructions -/

theorem Runs.op_gen {i σ} (hs : IsStraight i) (hd : DivOK i σ)
    (hG : RegBound okR okP σ → RegBound okR okP (opEff i σ)) :
    Runs okR okP (.op i) σ (opEff i σ) 1 := fun hσ => ⟨1, .op hs hσ (hG hσ) hd, le_rfl⟩

theorem Runs.const {d : ℕ} {c : ℝ} {σ} (h : okR c) :
    Runs okR okP (.op (.const d c)) σ ⟨update σ.regs d c, σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .const d c) trivial trivial (fun hσ => hσ.setReg h)

theorem Runs.add {d i j : ℕ} {σ} (h : okR (σ.regs i + σ.regs j)) :
    Runs okR okP (.op (.add d i j)) σ ⟨update σ.regs d (σ.regs i + σ.regs j), σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .add d i j) trivial trivial (fun hσ => hσ.setReg h)

theorem Runs.sub {d i j : ℕ} {σ} (h : okR (σ.regs i - σ.regs j)) :
    Runs okR okP (.op (.sub d i j)) σ ⟨update σ.regs d (σ.regs i - σ.regs j), σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .sub d i j) trivial trivial (fun hσ => hσ.setReg h)

theorem Runs.mul {d i j : ℕ} {σ} (h : okR (σ.regs i * σ.regs j)) :
    Runs okR okP (.op (.mul d i j)) σ ⟨update σ.regs d (σ.regs i * σ.regs j), σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .mul d i j) trivial trivial (fun hσ => hσ.setReg h)

theorem Runs.div {d i j : ℕ} {σ} (h : okR (σ.regs i / σ.regs j)) (hd : σ.regs j ≠ 0) :
    Runs okR okP (.op (.div d i j)) σ ⟨update σ.regs d (σ.regs i / σ.regs j), σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .div d i j) trivial hd (fun hσ => hσ.setReg h)

theorem Runs.load {d q : ℕ} {σ} :
    Runs okR okP (.op (.load d q)) σ ⟨update σ.regs d (σ.mem (σ.ptrs q)), σ.ptrs, σ.mem⟩ 1 :=
  Runs.op_gen (i := .load d q) trivial trivial (fun hσ => hσ.setReg (hσ.2.1 _))

theorem Runs.store {q i : ℕ} {σ} :
    Runs okR okP (.op (.store q i)) σ ⟨σ.regs, σ.ptrs, update σ.mem (σ.ptrs q) (σ.regs i)⟩ 1 :=
  Runs.op_gen (i := .store q i) trivial trivial (fun hσ => hσ.setMem (hσ.1 _))

theorem Runs.pset {q : ℕ} {c : ℤ} {σ} (h : okP c) :
    Runs okR okP (.op (.pset q c)) σ ⟨σ.regs, update σ.ptrs q c, σ.mem⟩ 1 :=
  Runs.op_gen (i := .pset q c) trivial trivial (fun hσ => hσ.setPtr h)

theorem Runs.pcopy {q q' : ℕ} {σ} :
    Runs okR okP (.op (.pcopy q q')) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q'), σ.mem⟩ 1 :=
  Runs.op_gen (i := .pcopy q q') trivial trivial (fun hσ => hσ.setPtr (hσ.2.2 _))

theorem Runs.pinc {q : ℕ} {σ} (h : okP (σ.ptrs q + 1)) :
    Runs okR okP (.op (.pinc q)) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q + 1), σ.mem⟩ 1 :=
  Runs.op_gen (i := .pinc q) trivial trivial (fun hσ => hσ.setPtr h)

theorem Runs.pdec {q : ℕ} {σ} (h : okP (σ.ptrs q - 1)) :
    Runs okR okP (.op (.pdec q)) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q - 1), σ.mem⟩ 1 :=
  Runs.op_gen (i := .pdec q) trivial trivial (fun hσ => hσ.setPtr h)

/-! ### Control flow -/

theorem Runs.ifleT {r a b σ σ' c} (hc : σ.regs r ≤ 0) (h : Runs okR okP a σ σ' c) :
    Runs okR okP (.ifle r a b) σ σ' (c + 2) := fun hσ => by
  obtain ⟨t, e, ht⟩ := h hσ; exact ⟨t + 1, .ifleT hc e, by omega⟩

theorem Runs.ifleF {r a b σ σ' c} (hc : ¬ σ.regs r ≤ 0) (h : Runs okR okP b σ σ' c) :
    Runs okR okP (.ifle r a b) σ σ' (c + 2) := fun hσ => by
  obtain ⟨t, e, ht⟩ := h hσ; exact ⟨t + 2, .ifleF hc e, by omega⟩

theorem Runs.ifpleT {q q' a b σ σ' c} (hc : σ.ptrs q ≤ σ.ptrs q') (h : Runs okR okP a σ σ' c) :
    Runs okR okP (.ifple q q' a b) σ σ' (c + 2) := fun hσ => by
  obtain ⟨t, e, ht⟩ := h hσ; exact ⟨t + 1, .ifpleT hc e, by omega⟩

theorem Runs.ifpleF {q q' a b σ σ' c} (hc : ¬ σ.ptrs q ≤ σ.ptrs q') (h : Runs okR okP b σ σ' c) :
    Runs okR okP (.ifple q q' a b) σ σ' (c + 2) := fun hσ => by
  obtain ⟨t, e, ht⟩ := h hσ; exact ⟨t + 2, .ifpleF hc e, by omega⟩

/-- Pointer-counted `while ptrs q' < ptrs q` loop with an indexed state family:
iteration `j` goes from `x j` to `x (j+1)`; the loop exits at `x N`. -/
theorem Runs.whilePgt_family {q q' : ℕ} {body : Stmt} (N c : ℕ) (x : ℕ → St)
    (hcont : ∀ j < N, ¬ (x j).ptrs q ≤ (x j).ptrs q' ∧ Runs okR okP body (x j) (x (j + 1)) c)
    (hstop : (x N).ptrs q ≤ (x N).ptrs q') :
    Runs okR okP (.whilePgt q q' body) (x 0) (x N) (N * (c + 2) + 1) := by
  intro hσ
  suffices H : ∀ k i, i + k = N → RegBound okR okP (x i) →
      ∃ t, Exec (RegBound okR okP) (.whilePgt q q' body) (x i) (x N) t ∧ t ≤ k * (c + 2) + 1 by
    exact H N 0 (by omega) hσ
  intro k
  induction k with
  | zero =>
    intro i hi hb
    obtain rfl : i = N := by omega
    exact ⟨1, .whilePgtExit hb hstop, by omega⟩
  | succ k ih =>
    intro i hi hb
    obtain ⟨hc, hbody⟩ := hcont i (by omega)
    obtain ⟨t, e, ht⟩ := hbody hb
    obtain ⟨t', e', ht'⟩ := ih (i + 1) (by omega) e.finish
    exact ⟨t + 2 + t', .whilePgtStep hc e e', by rw [Nat.succ_mul]; omega⟩

/-- Same for `while 0 < regs r`. -/
theorem Runs.whileGt_family {r : ℕ} {body : Stmt} (N c : ℕ) (x : ℕ → St)
    (hcont : ∀ j < N, ¬ (x j).regs r ≤ 0 ∧ Runs okR okP body (x j) (x (j + 1)) c)
    (hstop : (x N).regs r ≤ 0) :
    Runs okR okP (.whileGt r body) (x 0) (x N) (N * (c + 2) + 1) := by
  intro hσ
  suffices H : ∀ k i, i + k = N → RegBound okR okP (x i) →
      ∃ t, Exec (RegBound okR okP) (.whileGt r body) (x i) (x N) t ∧ t ≤ k * (c + 2) + 1 by
    exact H N 0 (by omega) hσ
  intro k
  induction k with
  | zero =>
    intro i hi hb
    obtain rfl : i = N := by omega
    exact ⟨1, .whileGtExit hb hstop, by omega⟩
  | succ k ih =>
    intro i hi hb
    obtain ⟨hc, hbody⟩ := hcont i (by omega)
    obtain ⟨t, e, ht⟩ := hbody hb
    obtain ⟨t', e', ht'⟩ := ih (i + 1) (by omega) e.finish
    exact ⟨t + 2 + t', .whileGtStep hc e e', by rw [Nat.succ_mul]; omega⟩

/-! ### Iterated pointer decrements -/

/-- `m` copies of an instruction. -/
def rep (m : ℕ) (i : RAMInstr) : Stmt := seqs (List.replicate m (.op i))

theorem Runs.rep_pdec {q : ℕ} (m : ℕ) {σ : St} (hP : ∀ k : ℕ, k ≤ m → okP (σ.ptrs q - k)) :
    Runs okR okP (rep m (.pdec q)) σ ⟨σ.regs, update σ.ptrs q (σ.ptrs q - m), σ.mem⟩ m := by
  induction m generalizing σ with
  | zero => exact Runs.skip.of_eq (by ext <;> simp)
  | succ m ih =>
    have h1 := Runs.pdec (okR := okR) (okP := okP) (q := q) (σ := σ) (by simpa using hP 1 (by omega))
    have h2 := ih (σ := ⟨σ.regs, update σ.ptrs q (σ.ptrs q - 1), σ.mem⟩) (fun k hk => by
      simpa [sub_sub, add_comm] using hP (k + 1) (by omega))
    have := Runs.seqs_cons h1 h2
    refine (this.mono (by omega)).of_eq ?_
    ext <;> simp [sub_sub, add_comm]

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_macros =====
section

/-!
RAMSCALE macros: the RAMPLAN array layout (`addr k e = -(2+k) - 64 e`), random access by
recomputing pointers, pointer ↔ real conversion, a pointer-counted `for` loop.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- All pointer values of absolute value at most `PB` are acceptable. -/
def PtrOK (okP : ℤ → Prop) (PB : ℕ) : Prop := ∀ z : ℤ, |z| ≤ PB → okP z

theorem PtrOK.of_le {PB : ℕ} (h : PtrOK okP PB) {z : ℤ} (hz : |z| ≤ PB) : okP z := h z hz

/-! ### Layout -/

/-- Address of element `e` of work array `k` (RAMPLAN.md). -/
def addr (k e : ℕ) : ℤ := -(2 + (k : ℤ)) - 64 * e

/-- Contents of work array `k`. -/
def arr (σ : St) (k e : ℕ) : ℝ := σ.mem (addr k e)

theorem addr_inj {k k' e e' : ℕ} (hk : k < 64) (hk' : k' < 64) (h : addr k e = addr k' e') :
    k = k' ∧ e = e' := by
  unfold addr at h; omega

theorem addr_neg (k e : ℕ) : addr k e ≤ -2 := by unfold addr; omega

theorem addr_ne_of_ne {k k' e e' : ℕ} (hk : k < 64) (hk' : k' < 64) (h : k ≠ k' ∨ e ≠ e') :
    addr k e ≠ addr k' e' := fun he => by
  have := addr_inj hk hk' he; omega

/-- The three ptr registers every macro relies on: `Z` holds `0`. -/
def Z : ℕ := 200
/-- Real register holding `1`. -/
def ONE : ℕ := 200

/-! ### `ptrArr q k e c`: `ptrs q := addr k (ptrs e)` -/

def ptrArr (q k e c : ℕ) : Stmt :=
  seqs [op (.pset q (-(2 + (k : ℤ)))), op (.pcopy c e),
    whilePgt c Z (seq (rep 64 (.pdec q)) (op (.pdec c)))]

theorem ptrArr_spec {q k e c : ℕ} (hqc : q ≠ c) (hqe : q ≠ e) (hqZ : q ≠ Z) (hcZ : c ≠ Z)
    {σ : St} {E : ℕ} (he : σ.ptrs e = E) (hZ : σ.ptrs Z = 0) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 2 + k + 64 * E + 64 ≤ PB) :
    Runs okR okP (ptrArr q k e c) σ
      ⟨σ.regs, update (update σ.ptrs q (addr k E)) c 0, σ.mem⟩ (67 * E + 3) := by
  let x : ℕ → St := fun j =>
    ⟨σ.regs, update (update σ.ptrs q (-(2 + (k : ℤ)) - 64 * j)) c ((E : ℤ) - j), σ.mem⟩
  have h1 := Runs.pset (okR := okR) (okP := okP) (q := q) (c := -(2 + (k : ℤ))) (σ := σ)
    (hP _ (by rw [abs_le]; constructor <;> omega))
  have h2 := Runs.pcopy (okR := okR) (okP := okP) (q := c) (q' := e)
    (σ := ⟨σ.regs, update σ.ptrs q (-(2 + (k : ℤ))), σ.mem⟩)
  have hx0 : (⟨σ.regs, update (update σ.ptrs q (-(2 + (k : ℤ)))) c
      ((update σ.ptrs q (-(2 + (k : ℤ)))) e), σ.mem⟩ : St) = x 0 := by
    simp only [x, update_of_ne (Ne.symm hqe), he]; congr 2 <;> simp
  rw [hx0] at h2
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := c) (q' := Z)
    (body := seq (rep 64 (.pdec q)) (op (.pdec c))) E 65 x
    (by
      intro j hj
      refine ⟨?_, ?_⟩
      · simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega
      · have r1 := Runs.rep_pdec (okR := okR) (okP := okP) (q := q) 64 (σ := x j) (fun m hm => by
          apply hP; simp only [x, update_of_ne hqc, update_self]; rw [abs_le]; constructor <;> omega)
        have r2 := Runs.pdec (okR := okR) (okP := okP) (q := c)
          (σ := ⟨(x j).regs, update (x j).ptrs q ((x j).ptrs q - 64), (x j).mem⟩) (by
          apply hP; simp only [x, update_of_ne hqc.symm, update_self]; rw [abs_le]; constructor <;> omega)
        refine (Runs.seq r1 r2).of_eq ?_
        simp only [x]
        ext a <;> simp only
        · by_cases hac : a = c
          · subst hac; simp [update_of_ne hqc.symm]; ring
          · by_cases haq : a = q
            · subst haq; simp [update_of_ne hqc]; push_cast; ring
            · simp [update_of_ne hac, update_of_ne haq])
    (by simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega)
  have := Runs.seqs_cons h1 (Runs.seqs_cons h2 (Runs.seqs_cons hloop Runs.seqs_nil))
  refine (this.mono (by nlinarith)).of_eq ?_
  simp only [x, addr]; congr 1; simp

/-! ### `ptrToReal r e c`: `regs r := ptrs e` (scratch pointer `c`) -/

def ptrToReal (r e c : ℕ) : Stmt :=
  seqs [op (.const r 0), op (.pcopy c e), whilePgt c Z (seq (op (.add r r ONE)) (op (.pdec c)))]

theorem ptrToReal_spec {r e c : ℕ} (hrO : r ≠ ONE) (hcZ : c ≠ Z) {σ : St} {E : ℕ}
    (he : σ.ptrs e = E) (hZ : σ.ptrs Z = 0) (hone : σ.regs ONE = 1) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : E ≤ PB) (hR : ∀ k : ℕ, k ≤ E → okR (k : ℝ)) :
    Runs okR okP (ptrToReal r e c) σ
      ⟨update σ.regs r (E : ℝ), update σ.ptrs c 0, σ.mem⟩ (4 * E + 3) := by
  let x : ℕ → St := fun j => ⟨update σ.regs r (j : ℝ), update σ.ptrs c ((E : ℤ) - j), σ.mem⟩
  have h1 := Runs.const (okR := okR) (okP := okP) (d := r) (c := 0) (σ := σ) (by simpa using hR 0 (by omega))
  have h2 := Runs.pcopy (okR := okR) (okP := okP) (q := c) (q' := e)
    (σ := ⟨update σ.regs r 0, σ.ptrs, σ.mem⟩)
  have hx0 : (⟨update σ.regs r 0, update σ.ptrs c (σ.ptrs e), σ.mem⟩ : St) = x 0 := by
    simp [x, he]
  simp only at h2; rw [hx0] at h2
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := c) (q' := Z)
    (body := seq (op (.add r r ONE)) (op (.pdec c))) E 2 x
    (by
      intro j hj
      refine ⟨?_, ?_⟩
      · simp only [x, update_self, update_of_ne hcZ.symm, hZ]; omega
      · have r1 := Runs.add (okR := okR) (okP := okP) (d := r) (i := r) (j := ONE) (σ := x j) (by
          simp only [x, update_self, update_of_ne hrO.symm, hone]
          exact_mod_cast hR (j + 1) (by omega))
        have r2 := Runs.pdec (okR := okR) (okP := okP) (q := c)
          (σ := ⟨update (x j).regs r ((x j).regs r + (x j).regs ONE), (x j).ptrs, (x j).mem⟩) (by
          apply hP; simp only [x, update_self]; rw [abs_le]; constructor <;> omega)
        refine (Runs.seq r1 r2).of_eq ?_
        simp only [x, update_self, update_of_ne hrO.symm, hone, update_idem]
        congr 2 <;> push_cast <;> ring)
    (by simp only [x, update_self, update_of_ne hcZ.symm, hZ]; omega)
  have := Runs.seqs_cons h1 (Runs.seqs_cons h2 (Runs.seqs_cons hloop Runs.seqs_nil))
  refine (this.mono (by nlinarith)).of_eq ?_
  simp [x]

/-! ### Pointer-counted `for` loop with an invariant -/

/-- `for i := ptrs i while ptrs i < ptrs hi`: alias of `forUp`. Invariant version. -/
theorem Runs.forUp_inv {i hi : ℕ} {body : Stmt} (a : ℤ) (N c : ℕ) (J : ℕ → St → Prop)
    (hbody : ∀ j < N, ∀ x, J j x → x.ptrs i = a + j → x.ptrs hi = a + N →
      ∃ y, Runs okR okP body x y c ∧ y.ptrs i = a + j ∧ y.ptrs hi = a + N ∧
        okP (a + j + 1) ∧ J (j + 1) ⟨y.regs, update y.ptrs i (a + j + 1), y.mem⟩)
    (x : St) (hx : J 0 x) (hxi : x.ptrs i = a) (hxh : x.ptrs hi = a + N) :
    ∃ y, Runs okR okP (forUp i hi body) x y (N * (c + 3) + 1) ∧ J N y ∧ y.ptrs i = a + N ∧
      y.ptrs hi = a + N := by
  -- direct construction via recursion
  have step : ∀ j < N, ∀ y, J j y → y.ptrs i = a + j → y.ptrs hi = a + N →
      ∃ z, Runs okR okP (Stmt.seq body (op (.pinc i))) y z (c + 1) ∧ J (j + 1) z ∧
        z.ptrs i = a + (j + 1 : ℕ) ∧ z.ptrs hi = a + N := by
    intro j hj y hJ hyi hyh
    obtain ⟨y', hb, hy'i, hy'h, hok, hJ'⟩ := hbody j hj y hJ hyi hyh
    have hp := Runs.pinc (okR := okR) (okP := okP) (q := i) (σ := y') (by rw [hy'i]; exact hok)
    refine ⟨_, Runs.seq hb hp, by simpa [hy'i] using hJ', by simp [hy'i]; ring, ?_⟩
    by_cases h : hi = i
    · subst h; rw [hy'i] at hy'h; simp only [update_self]; omega
    · simp [update_of_ne h, hy'h]
  classical
  let F : ℕ → St := fun j => Nat.rec x (fun j y =>
    if h : j < N ∧ J j y ∧ y.ptrs i = a + j ∧ y.ptrs hi = a + N then
      Classical.choose (step j h.1 y h.2.1 h.2.2.1 h.2.2.2) else y) j
  have hF : ∀ j ≤ N, J j (F j) ∧ (F j).ptrs i = a + j ∧ (F j).ptrs hi = a + N := by
    intro j hj
    induction j with
    | zero => exact ⟨hx, by simpa [F] using hxi, hxh⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hc : j < N ∧ J j (F j) ∧ (F j).ptrs i = a + j ∧ (F j).ptrs hi = a + N :=
        ⟨by omega, h1, h2, h3⟩
      have e : F (j + 1) = Classical.choose (step j hc.1 (F j) hc.2.1 hc.2.2.1 hc.2.2.2) := by
        show dite _ _ _ = _; rw [dif_pos hc]
      have := Classical.choose_spec (step j hc.1 (F j) hc.2.1 hc.2.2.1 hc.2.2.2)
      rw [e]; exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩
  have hFs : ∀ j < N, Runs okR okP (Stmt.seq body (op (.pinc i))) (F j) (F (j + 1)) (c + 1) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hF j hj.le
    have hc : j < N ∧ J j (F j) ∧ (F j).ptrs i = a + j ∧ (F j).ptrs hi = a + N :=
      ⟨hj, h1, h2, h3⟩
    show Runs okR okP _ (F j) (dite _ _ _) _
    rw [dif_pos hc]
    exact (Classical.choose_spec (step j hc.1 (F j) hc.2.1 hc.2.2.1 hc.2.2.2)).1
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := hi) (q' := i)
    (body := Stmt.seq body (op (.pinc i))) N (c + 1) F
    (fun j hj => ⟨by
      obtain ⟨-, h2, h3⟩ := hF j hj.le; rw [h2, h3]; omega, hFs j hj⟩)
    (by obtain ⟨-, h2, h3⟩ := hF N le_rfl; rw [h2, h3])
  obtain ⟨h1, h2, h3⟩ := hF N le_rfl
  exact ⟨F N, hloop.mono (by nlinarith), h1, h2, h3⟩

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_mac2 =====
section

/-!
RAMSCALE: frames, counting loops, matrix-input addressing, array load/store.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-! ### Frames -/

/-- `σ'` agrees with `σ` outside the real registers `rs`, pointer registers `ps` and work
arrays `ks`. -/
structure Fr (rs ps ks : List ℕ) (σ σ' : St) : Prop where
  regs : ∀ r, r ∉ rs → σ'.regs r = σ.regs r
  ptrs : ∀ p, p ∉ ps → σ'.ptrs p = σ.ptrs p
  mem : ∀ a, (∀ k ∈ ks, ∀ e, a ≠ addr k e) → σ'.mem a = σ.mem a

theorem Fr.refl (σ : St) : Fr [] [] [] σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Fr.trans {rs ps ks rs' ps' ks' σ σ₁ σ₂} (h₁ : Fr rs ps ks σ σ₁) (h₂ : Fr rs' ps' ks' σ₁ σ₂) :
    Fr (rs ++ rs') (ps ++ ps') (ks ++ ks') σ σ₂ :=
  ⟨fun r hr => by simp only [List.mem_append, not_or] at hr; rw [h₂.regs r hr.2, h₁.regs r hr.1],
   fun p hp => by simp only [List.mem_append, not_or] at hp; rw [h₂.ptrs p hp.2, h₁.ptrs p hp.1],
   fun a ha => by
     rw [h₂.mem a (fun k hk => ha k (List.mem_append_right _ hk)),
       h₁.mem a (fun k hk => ha k (List.mem_append_left _ hk))]⟩

theorem Fr.mono {rs ps ks rs' ps' ks' σ σ'} (h : Fr rs ps ks σ σ') (h1 : rs ⊆ rs') (h2 : ps ⊆ ps')
    (h3 : ks ⊆ ks') : Fr rs' ps' ks' σ σ' :=
  ⟨fun r hr => h.regs r (fun h' => hr (h1 h')), fun p hp => h.ptrs p (fun h' => hp (h2 h')),
   fun a ha => h.mem a (fun k hk => ha k (h3 hk))⟩

theorem Fr.arr {rs ps ks σ σ'} (h : Fr rs ps ks σ σ') {k : ℕ} (hk : k < 64) (hks : ∀ k' ∈ ks, k' < 64 ∧ k' ≠ k)
    (e : ℕ) : arr σ' k e = arr σ k e :=
  h.mem _ (fun k' hk' e' => addr_ne_of_ne hk (hks k' hk').1 (Or.inl (hks k' hk').2.symm))

theorem Fr.inp {rs ps ks σ σ'} (h : Fr rs ps ks σ σ') {a : ℤ} (ha : -1 ≤ a) :
    σ'.mem a = σ.mem a :=
  h.mem a (fun k _ e he => by have := addr_neg k e; omega)

/-! ### Counting loops -/

/-- `while ptrs c > 0: ptrs q += 1; ptrs c -= 1`. -/
def incLoop (q c : ℕ) : Stmt := whilePgt c Z (seq (op (.pinc q)) (op (.pdec c)))

/-- `while ptrs c > 0: ptrs q -= 1; ptrs c -= 1`. -/
def decLoop (q c : ℕ) : Stmt := whilePgt c Z (seq (op (.pdec q)) (op (.pdec c)))

theorem incLoop_spec {q c : ℕ} (hqc : q ≠ c) (hqZ : q ≠ Z) (hcZ : c ≠ Z) {σ : St} {C : ℕ}
    (hc : σ.ptrs c = C) (hZ : σ.ptrs Z = 0)
    (hP : ∀ m : ℕ, m ≤ C → okP (σ.ptrs q + m) ∧ okP ((C : ℤ) - m)) :
    Runs okR okP (incLoop q c) σ
      ⟨σ.regs, update (update σ.ptrs q (σ.ptrs q + C)) c 0, σ.mem⟩ (4 * C + 1) := by
  let x : ℕ → St := fun j =>
    ⟨σ.regs, update (update σ.ptrs q (σ.ptrs q + j)) c ((C : ℤ) - j), σ.mem⟩
  have h0 : x 0 = σ := by
    simp only [x]; ext p <;> simp only
    simp only [update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp_all
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := c) (q' := Z)
    (body := seq (op (.pinc q)) (op (.pdec c))) C 2 x
    (by
      intro j hj
      refine ⟨?_, ?_⟩
      · simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega
      · have r1 := Runs.pinc (okR := okR) (okP := okP) (q := q) (σ := x j) (by
          simp only [x, update_of_ne hqc, update_self]; rw [add_assoc]
          exact_mod_cast (hP (j + 1) (by omega)).1)
        have r2 := Runs.pdec (okR := okR) (okP := okP) (q := c)
          (σ := ⟨(x j).regs, update (x j).ptrs q ((x j).ptrs q + 1), (x j).mem⟩) (by
          simp only [x, update_of_ne hqc.symm, update_self]
          have := (hP (j + 1) (by omega)).2; push_cast at this; rwa [sub_sub])
        refine (Runs.seq r1 r2).of_eq ?_
        simp only [x]
        ext p <;> simp only
        simp only [update_apply]; split_ifs <;> subst_vars <;> simp_all <;> push_cast <;> ring)
    (by simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega)
  rw [h0] at hloop
  refine (hloop.mono (by omega)).of_eq ?_
  simp only [x]; congr 1; simp

theorem decLoop_spec {q c : ℕ} (hqc : q ≠ c) (hqZ : q ≠ Z) (hcZ : c ≠ Z) {σ : St} {C : ℕ}
    (hc : σ.ptrs c = C) (hZ : σ.ptrs Z = 0)
    (hP : ∀ m : ℕ, m ≤ C → okP (σ.ptrs q - m) ∧ okP ((C : ℤ) - m)) :
    Runs okR okP (decLoop q c) σ
      ⟨σ.regs, update (update σ.ptrs q (σ.ptrs q - C)) c 0, σ.mem⟩ (4 * C + 1) := by
  let x : ℕ → St := fun j =>
    ⟨σ.regs, update (update σ.ptrs q (σ.ptrs q - j)) c ((C : ℤ) - j), σ.mem⟩
  have h0 : x 0 = σ := by
    simp only [x]; ext p <;> simp only
    simp only [update_apply]; split_ifs with h1 h2 <;> subst_vars <;> simp_all
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := c) (q' := Z)
    (body := seq (op (.pdec q)) (op (.pdec c))) C 2 x
    (by
      intro j hj
      refine ⟨?_, ?_⟩
      · simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega
      · have r1 := Runs.pdec (okR := okR) (okP := okP) (q := q) (σ := x j) (by
          simp only [x, update_of_ne hqc, update_self]; rw [sub_sub]
          exact_mod_cast (hP (j + 1) (by omega)).1)
        have r2 := Runs.pdec (okR := okR) (okP := okP) (q := c)
          (σ := ⟨(x j).regs, update (x j).ptrs q ((x j).ptrs q - 1), (x j).mem⟩) (by
          simp only [x, update_of_ne hqc.symm, update_self]
          have := (hP (j + 1) (by omega)).2; push_cast at this; rwa [sub_sub])
        refine (Runs.seq r1 r2).of_eq ?_
        simp only [x]
        ext p <;> simp only
        simp only [update_apply]; split_ifs <;> subst_vars <;> simp_all <;> push_cast <;> ring)
    (by simp only [x, update_self, update_of_ne hcZ.symm, update_of_ne hqZ.symm, hZ]; omega)
  rw [h0] at hloop
  refine (hloop.mono (by omega)).of_eq ?_
  simp only [x]; congr 1; simp

/-! ### Fixed pointer registers -/

/-- Pointer register holding `n`. -/
def PN : ℕ := 201
/-- Pointer register holding `2n`. -/
def P2N : ℕ := 202

/-- The persistent context of phase A. -/
def Ctx (n : ℕ) (σ : St) : Prop :=
  σ.ptrs Z = 0 ∧ σ.regs ONE = 1 ∧ σ.ptrs PN = n ∧ σ.ptrs P2N = 2 * n

theorem Ctx.of_fr {n rs ps ks σ σ'} (h : Ctx n σ) (hf : Fr rs ps ks σ σ') (hr : ONE ∉ rs)
    (hp : Z ∉ ps ∧ PN ∉ ps ∧ P2N ∉ ps) : Ctx n σ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [hf.ptrs _ hp.1, h1], by rw [hf.regs _ hr, h2], by rw [hf.ptrs _ hp.2.1, h3],
    by rw [hf.ptrs _ hp.2.2, h4]⟩

/-- Pointer values of absolute value at most `PB` are all acceptable, written as a hypothesis
with an explicit lower bound on `PB` in each lemma. -/
theorem okP_of {PB : ℕ} (hP : PtrOK okP PB) {z : ℤ} (h1 : -(PB : ℤ) ≤ z) (h2 : z ≤ PB) : okP z :=
  hP z (abs_le.2 ⟨h1, h2⟩)

/-! ### Matrix input addressing: `ptrs q := 1 + I*n + J` -/

def ptrIn (q i j c c2 : ℕ) : Stmt :=
  seqs [op (.pset q 1), op (.pcopy c2 Z), op (.pcopy c i),
    whilePgt c Z (seqs [op (.pcopy c2 PN), incLoop q c2, op (.pdec c)]),
    op (.pcopy c j), incLoop q c]

theorem ptrIn_spec {q i j c c2 : ℕ} (hqc : q ≠ c) (hqc2 : q ≠ c2) (hcc2 : c ≠ c2)
    (hq : q ∉ [Z, PN, i, j]) (hc : c ∉ [Z, PN, i, j]) (hc2 : c2 ∉ [Z, PN, i, j])
    {n : ℕ} {σ : St} (hZ : σ.ptrs Z = 0) (hn : σ.ptrs PN = n) {I J : ℕ} (hi : σ.ptrs i = I)
    (hj : σ.ptrs j = J) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 1 + I * n + J + n + I ≤ PB) :
    ∃ σ', Runs okR okP (ptrIn q i j c c2) σ σ' (I * (4 * n + 5) + 4 * J + 7) ∧
      Fr [] [q, c, c2] [] σ σ' ∧ σ'.ptrs q = 1 + I * n + J := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq hc hc2
  have ok : ∀ z : ℤ, 0 ≤ z → z ≤ 1 + I * n + J + n + I → okP z := fun z h1 h2 =>
    okP_of hP (by omega) (by push_cast at hPB; omega)
  let x : ℕ → St := fun t =>
    ⟨σ.regs, update (update (update σ.ptrs q (1 + t * n)) c2 0) c ((I : ℤ) - t), σ.mem⟩
  have h1 := Runs.pset (okR := okR) (okP := okP) (q := q) (c := 1) (σ := σ) (ok 1 (by omega) (by omega))
  have h2 := Runs.pcopy (okR := okR) (okP := okP) (q := c2) (q' := Z)
    (σ := ⟨σ.regs, update σ.ptrs q 1, σ.mem⟩)
  have h3 := Runs.pcopy (okR := okR) (okP := okP) (q := c) (q' := i)
    (σ := ⟨σ.regs, update (update σ.ptrs q 1) c2 ((update σ.ptrs q 1) Z), σ.mem⟩)
  have e0 : (⟨σ.regs, update (update (update σ.ptrs q 1) c2 ((update σ.ptrs q 1) Z)) c
      ((update (update σ.ptrs q 1) c2 ((update σ.ptrs q 1) Z)) i), σ.mem⟩ : St) = x 0 := by
    simp only [x, update_of_ne (Ne.symm hq.1), update_of_ne (Ne.symm hq.2.2.1),
      update_of_ne (Ne.symm hc2.2.2.1), hZ, hi]; simp
  simp only at h3; rw [e0] at h3
  have hloop := Runs.whilePgt_family (okR := okR) (okP := okP) (q := c) (q' := Z)
    (body := seqs [op (.pcopy c2 PN), incLoop q c2, op (.pdec c)]) I (4 * n + 3) x
    (by
      intro t ht
      refine ⟨?_, ?_⟩
      · simp only [x, update_self, update_of_ne (Ne.symm hc.1), update_of_ne (Ne.symm hc2.1),
          update_of_ne (Ne.symm hq.1), hZ]; omega
      · have r1 := Runs.pcopy (okR := okR) (okP := okP) (q := c2) (q' := PN) (σ := x t)
        set y1 : St := ⟨(x t).regs, update (x t).ptrs c2 ((x t).ptrs PN), (x t).mem⟩
        have hy1c2 : y1.ptrs c2 = n := by
          simp [y1, x, update_of_ne (Ne.symm hc.2.1), update_of_ne (Ne.symm hc2.2.1),
            update_of_ne (Ne.symm hq.2.1), hn]
        have hy1q : y1.ptrs q = 1 + t * n := by
          simp [y1, x, update_of_ne hqc2, update_of_ne hqc]
        have r2 := incLoop_spec (okR := okR) (okP := okP) (q := q) (c := c2) hqc2 hq.1 hc2.1
          (σ := y1) (C := n) hy1c2 (by
            simp [y1, x, update_of_ne (Ne.symm hc.1), update_of_ne (Ne.symm hc2.1), update_of_ne (Ne.symm hq.1), hZ])
          (fun m hm => ⟨ok _ (by rw [hy1q]; positivity) (by
            rw [hy1q]; have : t * n + n ≤ I * n := by nlinarith
            push_cast; nlinarith), ok _ (by omega) (by omega)⟩)
        have r3 := Runs.pdec (okR := okR) (okP := okP) (q := c)
          (σ := ⟨y1.regs, update (update y1.ptrs q (y1.ptrs q + n)) c2 0, y1.mem⟩) (by
            have hy1c : y1.ptrs c = (I : ℤ) - t := by simp [y1, x, update_of_ne hcc2]
            show okP ((update (update y1.ptrs q (y1.ptrs q + n)) c2 0) c - 1)
            rw [update_of_ne hcc2, update_of_ne hqc.symm, hy1c]
            have hb : (I : ℤ) - t - 1 ≤ 1 + I * n + J + n + I := by
              have : (0 : ℤ) ≤ (I : ℤ) * n := by positivity
              omega
            exact ok _ (by omega) hb)
        refine ((Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 Runs.seqs_nil))).mono
          (by omega)).of_eq ?_
        simp only [y1, x]
        ext p <;> simp only
        simp only [update_apply]
        split_ifs <;> subst_vars <;> simp_all <;> push_cast <;> ring)
    (by simp only [x, update_self, update_of_ne (Ne.symm hc.1), update_of_ne (Ne.symm hc2.1),
          update_of_ne (Ne.symm hq.1), hZ]; omega)
  have h4 := Runs.pcopy (okR := okR) (okP := okP) (q := c) (q' := j) (σ := x I)
  set y : St := ⟨(x I).regs, update (x I).ptrs c ((x I).ptrs j), (x I).mem⟩
  have hyc : y.ptrs c = J := by
    simp [y, x, update_of_ne (Ne.symm hc.2.2.2), update_of_ne (Ne.symm hc2.2.2.2), update_of_ne (Ne.symm hq.2.2.2), hj]
  have hyq : y.ptrs q = 1 + I * n := by simp [y, x, update_of_ne hqc, update_of_ne hqc2]
  have h5 := incLoop_spec (okR := okR) (okP := okP) (q := q) (c := c) hqc hq.1 hc.1 (σ := y) (C := J)
    hyc (by simp [y, x, update_of_ne (Ne.symm hc.1), update_of_ne (Ne.symm hc2.1), update_of_ne (Ne.symm hq.1), hZ])
    (fun m hm => ⟨ok _ (by rw [hyq]; positivity) (by rw [hyq]; push_cast; nlinarith),
      ok _ (by omega) (by omega)⟩)
  have := Runs.seqs_cons h1 (Runs.seqs_cons h2 (Runs.seqs_cons h3 (Runs.seqs_cons hloop
    (Runs.seqs_cons h4 (Runs.seqs_cons h5 Runs.seqs_nil)))))
  refine ⟨_, this.mono (by nlinarith), ⟨fun _ _ => rfl, fun p hp => ?_, fun _ _ => rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp [y, x, update_of_ne hp.1, update_of_ne hp.2.1, update_of_ne hp.2.2]
  · simp [update_of_ne hqc, hyq]

/-! ### Array load/store through recomputed pointers (scratch pointers `Q1 = 210`, `C1 = 211`) -/

def Q1 : ℕ := 210
def C1 : ℕ := 211

def loadArr (d k e : ℕ) : Stmt := seq (ptrArr Q1 k e C1) (op (.load d Q1))
def storeArr (k e r : ℕ) : Stmt := seq (ptrArr Q1 k e C1) (op (.store Q1 r))

theorem loadArr_spec {d k e : ℕ} (he1 : e ≠ Q1) {σ : St} {E : ℕ} (he : σ.ptrs e = E)
    (hZ : σ.ptrs Z = 0) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 2 + k + 64 * E + 64 ≤ PB) :
    ∃ σ', Runs okR okP (loadArr d k e) σ σ' (67 * E + 4) ∧ Fr [d] [Q1, C1] [] σ σ' ∧
      σ'.regs d = arr σ k E := by
  have h1 := ptrArr_spec (okR := okR) (okP := okP) (q := Q1) (k := k) (e := e) (c := C1)
    (by decide) he1.symm (by decide) (by decide) he hZ hP hPB
  have h2 := Runs.load (okR := okR) (okP := okP) (d := d) (q := Q1)
    (σ := ⟨σ.regs, update (update σ.ptrs Q1 (addr k E)) C1 0, σ.mem⟩)
  have h := Runs.seq h1 h2
  refine ⟨_, h.mono le_rfl, ⟨fun r hr => ?_, fun p hp => ?_, fun _ _ => rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [update_of_ne hr]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp [update_of_ne hp.1, update_of_ne hp.2]
  · simp [arr, update_of_ne (show Q1 ≠ C1 by decide)]

theorem storeArr_spec {k e r : ℕ} (he1 : e ≠ Q1) {σ : St} {E : ℕ} (he : σ.ptrs e = E)
    (hZ : σ.ptrs Z = 0) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 2 + k + 64 * E + 64 ≤ PB) :
    ∃ σ', Runs okR okP (storeArr k e r) σ σ' (67 * E + 4) ∧ Fr [] [Q1, C1] [k] σ σ' ∧
      σ'.mem = update σ.mem (addr k E) (σ.regs r) := by
  have h1 := ptrArr_spec (okR := okR) (okP := okP) (q := Q1) (k := k) (e := e) (c := C1)
    (by decide) he1.symm (by decide) (by decide) he hZ hP hPB
  have h2 := Runs.store (okR := okR) (okP := okP) (q := Q1) (i := r)
    (σ := ⟨σ.regs, update (update σ.ptrs Q1 (addr k E)) C1 0, σ.mem⟩)
  have h := Runs.seq h1 h2
  refine ⟨_, h.mono le_rfl, ⟨fun _ _ => rfl, fun p hp => ?_, fun a ha => ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp [update_of_ne hp.1, update_of_ne hp.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at ha
    simp [update_of_ne (show Q1 ≠ C1 by decide), update_of_ne (ha E)]
  · simp [update_of_ne (show Q1 ≠ C1 by decide)]

/-- Matrix input load: `regs d := mem (1 + I n + J)` (scratch pointers `Q2 = 212, C2 = 213,
C3 = 214`). -/
def Q2 : ℕ := 212
def C2 : ℕ := 213
def C3 : ℕ := 214

def loadIn (d i j : ℕ) : Stmt := seq (ptrIn Q2 i j C2 C3) (op (.load d Q2))

theorem loadIn_spec {d i j : ℕ} (hi2 : i ∉ [Q2, C2, C3]) (hj2 : j ∉ [Q2, C2, C3]) {n : ℕ}
    {σ : St} (hZ : σ.ptrs Z = 0) (hn : σ.ptrs PN = n) {I J : ℕ} (hi : σ.ptrs i = I)
    (hj : σ.ptrs j = J) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 1 + I * n + J + n + I ≤ PB) :
    ∃ σ', Runs okR okP (loadIn d i j) σ σ' (I * (4 * n + 5) + 4 * J + 8) ∧
      Fr [d] [Q2, C2, C3] [] σ σ' ∧ σ'.regs d = σ.mem (1 + I * n + J) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, Q2, C2, C3] at hi2 hj2
  obtain ⟨σ1, h1, f1, hq⟩ := ptrIn_spec (okR := okR) (okP := okP) (q := Q2) (i := i) (j := j)
    (c := C2) (c2 := C3) (by decide) (by decide) (by decide)
    (by simp [Z, PN, Q2]; omega) (by simp [Z, PN, C2]; omega) (by simp [Z, PN, C3]; omega)
    hZ hn hi hj hP hPB
  have h2 := Runs.load (okR := okR) (okP := okP) (d := d) (q := Q2) (σ := σ1)
  have h := Runs.seq h1 h2
  refine ⟨_, h.mono le_rfl, ?_, ?_⟩
  swap
  · simp only [update_self]
    rw [hq]
    have : (0 : ℤ) ≤ (I : ℤ) * n := by positivity
    exact f1.inp (by omega)
  refine ⟨fun r hr => ?_, fun p hp => ?_, fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [update_of_ne hr]; exact f1.regs r (by simp)
  · exact f1.ptrs p hp
  · exact f1.mem a (by simp)

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_mirror =====
section

/-!
RAMSCALE: pure facts about the functional phase A (`Def_DetPermanentApprox_Alg_Scale`) used to
relate it to the RAM implementation: vertex indexing, prefix folds, encodings.
-/

namespace DetPermanentApprox.Alg.SCM

open DetPermanentApprox.Main DetPermanentApprox.Alg

variable {n : ℕ}

/-- Index of a vertex in `vlist n`. -/
def vidx : Vertex n → ℕ
  | .inl i => i
  | .inr j => n + j

theorem vidx_lt (v : Vertex n) : vidx v < 2 * n := by
  cases v with
  | inl i => simp [vidx]; omega
  | inr j => simp [vidx]; omega

theorem vidx_inj : Function.Injective (vidx (n := n)) := by
  intro v w h
  cases v <;> cases w <;> simp [vidx] at h <;> first | (congr 1; ext; omega) | omega

theorem vlist_length : (vlist n).length = 2 * n := by simp [vlist]; ring

theorem vlist_get_lt (u : ℕ) (hu : u < (vlist n).length) (h : u < n) :
    (vlist n)[u] = .inl ⟨u, h⟩ := by
  simp only [vlist]
  rw [List.getElem_append_left (by simpa using h)]; simp

theorem vlist_get_ge (u : ℕ) (hu : u < (vlist n).length) (h : n ≤ u) :
    (vlist n)[u] = .inr ⟨u - n, by rw [vlist_length] at hu; omega⟩ := by
  simp only [vlist]
  rw [List.getElem_append_right (by simpa using h)]; simp

theorem vidx_get (u : ℕ) (hu : u < (vlist n).length) : vidx ((vlist n)[u]) = u := by
  by_cases h : u < n
  · rw [vlist_get_lt u hu h]; rfl
  · rw [vlist_get_ge u hu (by omega)]; simp [vidx]; omega

/-- The vertex with index `u < 2n`. -/
def vof (u : ℕ) (hu : u < 2 * n) : Vertex n :=
  (vlist n)[u]'(by rw [vlist_length]; exact hu)

theorem vidx_vof (u : ℕ) (hu : u < 2 * n) : vidx (vof u hu) = u := vidx_get u _

theorem vof_vidx (v : Vertex n) : vof (vidx v) (vidx_lt v) = v :=
  vidx_inj (vidx_vof _ _)

theorem vof_lt (u : ℕ) (hu : u < 2 * n) (h : u < n) : vof u hu = .inl ⟨u, h⟩ :=
  vlist_get_lt u _ h

theorem vof_ge (u : ℕ) (hu : u < 2 * n) (h : n ≤ u) :
    vof u hu = .inr ⟨u - n, by omega⟩ := vlist_get_ge u _ h

/-- Prefix fold. -/
theorem maxFold_take_succ {V : Type} (L : List V) (f : V → ℝ) (b : ℝ) (u : ℕ)
    (hu : u < L.length) :
    maxFold (L.take (u + 1)) f b = max (maxFold (L.take u) f b) (f L[u]) := by
  simp only [maxFold]
  rw [List.take_succ_eq_append_getElem hu, List.foldl_append]; rfl

theorem maxFold_take_length {V : Type} (L : List V) (f : V → ℝ) (b : ℝ) :
    maxFold (L.take L.length) f b = maxFold L f b := by simp

/-- Real encoding of a row mate: `-1` for none, `j` for `some j`. -/
def mateVal : Option (Fin n) → ℝ
  | none => -1
  | some j => (j : ℕ)

theorem mateVal_eq_iff (o : Option (Fin n)) (j : Fin n) :
    mateVal o = ((j : ℕ) : ℝ) ↔ o = some j := by
  cases o with
  | none => simp [mateVal]; have : (0 : ℝ) ≤ (j : ℕ) := by positivity
            intro h; linarith
  | some k => simp [mateVal, Fin.ext_iff]

theorem mateVal_none_iff (o : Option (Fin n)) : mateVal o + 1 ≤ 0 ↔ o = none := by
  cases o with
  | none => simp [mateVal]
  | some k => simp [mateVal]; have : (0 : ℝ) ≤ (k : ℕ) := by positivity
              linarith

/-- The arc weight read off from the matching (phase arcs) or not (final arcs). -/
noncomputable def arcOf (fin : Bool) (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) :
    Vertex n → Vertex n → ℝ :=
  if fin then finalArc A M else phaseArc A M

end DetPermanentApprox.Alg.SCM

end

-- ===== Sol_RAMSCALE_arc =====
section

/-!
RAMSCALE: computing the residual-arc weight `arcOf fin A M (vof u) (vof v)` of phase A.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-! ### Registers and arrays of phase A -/

abbrev T1 : ℕ := 210
abbrev T2 : ℕ := 211
abbrev T3 : ℕ := 212
abbrev T4 : ℕ := 213
abbrev T5 : ℕ := 214
abbrev ARC : ℕ := 215
abbrev PU : ℕ := 220
abbrev PV : ℕ := 221
abbrev JJ : ℕ := 222
abbrev CC : ℕ := 215

abbrev kMATE : ℕ := 40
abbrev kOMATE : ℕ := 41
abbrev kD : ℕ := 42
abbrev kND : ℕ := 43
abbrev kLEV : ℕ := 44
abbrev kX : ℕ := 45
abbrev kY : ℕ := 46
abbrev kC : ℕ := 47

/-- The matrix is stored in the input region. -/
def Inp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : St) : Prop :=
  ∀ i j : Fin n, σ.mem (1 + (i : ℕ) * n + (j : ℕ)) = A i j

theorem Inp.of_fr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {rs ps ks σ σ'} (h : Inp A σ)
    (hf : Fr rs ps ks σ σ') : Inp A σ' := fun i j => by
  have : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * n := by positivity
  rw [hf.inp (by omega)]; exact h i j

/-- A row-mate function stored in array `k`. -/
def RepMate {n : ℕ} (k : ℕ) (M : RowMate n) (σ : St) : Prop :=
  ∀ i : Fin n, arr σ k i = mateVal (M i)

theorem RepMate.of_fr {n : ℕ} {k : ℕ} {M : RowMate n} {rs ps ks σ σ'} (h : RepMate k M σ)
    (hf : Fr rs ps ks σ σ') (hk : k < 64) (hks : ∀ k' ∈ ks, k' < 64 ∧ k' ≠ k) : RepMate k M σ' :=
  fun i => by rw [hf.arr hk hks]; exact h i


/-! ### `ptrSubN q s c`: `ptrs q := ptrs s - n` -/

def ptrSubN (q s c : ℕ) : Stmt := seqs [op (.pcopy q s), op (.pcopy c PN), decLoop q c]

theorem ptrSubN_spec {q s c : ℕ} (hqc : q ≠ c) (hq : q ∉ [Z, PN]) (hc : c ∉ [Z, PN, s])
    {n : ℕ} {σ : St} (hZ : σ.ptrs Z = 0) (hn : σ.ptrs PN = n) {S : ℕ} (hs : σ.ptrs s = S)
    (hSn : n ≤ S) {PB : ℕ} (hP : PtrOK okP PB) (hPB : S ≤ PB) :
    ∃ σ', Runs okR okP (ptrSubN q s c) σ σ' (4 * n + 3) ∧ Fr [] [q, c] [] σ σ' ∧
      σ'.ptrs q = (S : ℤ) - n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq hc
  have h1 := Runs.pcopy (okR := okR) (okP := okP) (q := q) (q' := s) (σ := σ)
  set σ1 : St := ⟨σ.regs, update σ.ptrs q (σ.ptrs s), σ.mem⟩
  have h2 := Runs.pcopy (okR := okR) (okP := okP) (q := c) (q' := PN) (σ := σ1)
  set σ2 : St := ⟨σ1.regs, update σ1.ptrs c (σ1.ptrs PN), σ1.mem⟩
  have hc2 : σ2.ptrs c = n := by simp [σ2, σ1, update_of_ne (Ne.symm hq.2), hn]
  have hq2 : σ2.ptrs q = S := by simp [σ2, σ1, update_of_ne hqc, hs]
  have h3 := decLoop_spec (okR := okR) (okP := okP) (q := q) (c := c) hqc hq.1 hc.1 (σ := σ2)
    (C := n) hc2 (by simp [σ2, σ1, update_of_ne (Ne.symm hc.1), update_of_ne (Ne.symm hq.1), hZ])
    (fun m hm => ⟨okP_of hP (by rw [hq2]; omega) (by rw [hq2]; omega),
      okP_of hP (by omega) (by omega)⟩)
  have h := Runs.seqs_cons h1 (Runs.seqs_cons h2 (Runs.seqs_cons h3 Runs.seqs_nil))
  refine ⟨_, h.mono (by omega), ⟨fun _ _ => rfl, fun p hp => ?_, fun _ _ => rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp [σ2, σ1, update_of_ne hp.1, update_of_ne hp.2]
  · simp [update_of_ne hqc, hq2]

/-! ### `matchTest i j`: `T4 := (MATE[ptrs i] - ptrs j)^2` -/

def matchTest (i j : ℕ) : Stmt :=
  seqs [loadArr T1 kMATE i, ptrToReal T2 j CC, op (.sub T3 T1 T2), op (.mul T4 T3 T3)]

theorem matchTest_spec {i j : ℕ} (hi : i ≠ Q1) (hj : j ∉ [Q1, C1]) {n : ℕ} {σ : St}
    (hctx : Ctx n σ) {I J : ℕ} (hI : σ.ptrs i = I) (hJ : σ.ptrs j = J) (hIn : I < n)
    {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hJn : J ≤ n)
    (hR : ∀ k : ℕ, k ≤ J → okR (k : ℝ)) (h3 : okR (arr σ kMATE I - J))
    (h4 : okR ((arr σ kMATE I - J) * (arr σ kMATE I - J))) :
    ∃ σ', Runs okR okP (matchTest i j) σ σ' (71 * n + 9) ∧
      Fr [T1, T2, T3, T4] [Q1, C1, CC] [] σ σ' ∧
      σ'.regs T4 = (arr σ kMATE I - J) * (arr σ kMATE I - J) := by
  obtain ⟨hZ, hone, -, -⟩ := hctx
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨σ1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T1) (k := kMATE) (e := i)
    hi hI hZ hP (by nlinarith)
  have hJ1 : σ1.ptrs j = J := by rw [f1.ptrs _ (by simpa using hj)]; exact hJ
  have r2 := ptrToReal_spec (okR := okR) (okP := okP) (r := T2) (e := j) (c := CC)
    (by decide) (by decide) (σ := σ1) hJ1 (by rw [f1.ptrs _ (by decide)]; exact hZ)
    (by rw [f1.regs _ (by decide)]; exact hone) hP (by nlinarith) hR
  set σ2 : St := ⟨update σ1.regs T2 (J : ℝ), update σ1.ptrs CC 0, σ1.mem⟩
  have r3 := Runs.sub (okR := okR) (okP := okP) (d := T3) (i := T1) (j := T2) (σ := σ2)
    (by simpa [σ2, e1] using h3)
  set σ3 : St := ⟨update σ2.regs T3 (σ2.regs T1 - σ2.regs T2), σ2.ptrs, σ2.mem⟩
  have r4 := Runs.mul (okR := okR) (okP := okP) (d := T4) (i := T3) (j := T3) (σ := σ3)
    (by simpa [σ3, σ2, e1] using h4)
  have h := Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    Runs.seqs_nil)))
  refine ⟨_, h.mono (by omega), ?_, by simp [σ3, σ2, e1]⟩
  have f2 : Fr [T2, T3, T4] [CC] [] σ1 ⟨update σ3.regs T4 (σ3.regs T3 * σ3.regs T3), σ3.ptrs, σ3.mem⟩ :=
    ⟨fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [σ3, σ2, update_of_ne hr.1, update_of_ne hr.2.1, update_of_ne hr.2.2],
     fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        simp [σ3, σ2, update_of_ne hp],
     fun _ _ => rfl⟩
  exact (f1.trans f2).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))

/-! ### `safeInv d x`: `regs d := 1 / regs x` (Lean semantics, `1/0 = 0`) -/

def safeInv (d x : ℕ) : Stmt :=
  seq (op (.mul T5 x x)) (ifle T5 (op (.const d 0)) (op (.div d ONE x)))

theorem safeInv_spec {d x : ℕ} (hd : d ≠ T5) (hx : x ≠ T5) {σ : St} (hone : σ.regs ONE = 1)
    (hO : ONE ≠ T5) (h0 : okR 0) (h2 : okR (σ.regs x * σ.regs x)) (hinv : okR (1 / σ.regs x)) :
    ∃ σ', Runs okR okP (safeInv d x) σ σ' 4 ∧ Fr [d, T5] [] [] σ σ' ∧
      σ'.regs d = 1 / σ.regs x := by
  have r1 := Runs.mul (okR := okR) (okP := okP) (d := T5) (i := x) (j := x) (σ := σ) h2
  set σ1 : St := ⟨update σ.regs T5 (σ.regs x * σ.regs x), σ.ptrs, σ.mem⟩
  have hx1 : σ1.regs x = σ.regs x := by simp [σ1, update_of_ne hx]
  by_cases hz : σ.regs x * σ.regs x ≤ 0
  · have hx0 : σ.regs x = 0 := by nlinarith [mul_self_nonneg (σ.regs x)]
    have r2 := Runs.const (okR := okR) (okP := okP) (d := d) (c := 0) (σ := σ1) h0
    have h := Runs.seq r1 (Runs.ifleT (r := T5) (b := op (.div d ONE x)) (by simp [σ1, hz]) r2)
    refine ⟨_, h.mono (by omega), ⟨fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, by simp [hx0]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [σ1, update_of_ne hr.1, update_of_ne hr.2]
  · have hx0 : σ.regs x ≠ 0 := fun h => hz (by simp [h])
    have r2 := Runs.div (okR := okR) (okP := okP) (d := d) (i := ONE) (j := x) (σ := σ1)
      (by simp [σ1, update_of_ne hO, hone, update_of_ne hx]; simpa using hinv)
      (by rw [hx1]; exact hx0)
    have h := Runs.seq r1 (Runs.ifleF (r := T5) (a := op (.const d 0)) (by simp [σ1, hz]) r2)
    refine ⟨_, h.mono (by omega), ⟨fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [σ1, update_of_ne hr.1, update_of_ne hr.2]
    · simp [σ1, update_of_ne hO, hone, update_of_ne hx]

theorem Fr.setReg (σ : St) (d : ℕ) (v : ℝ) : Fr [d] [] [] σ ⟨update σ.regs d v, σ.ptrs, σ.mem⟩ :=
  ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [update_of_ne hr],
   fun _ _ => rfl, fun _ _ => rfl⟩

theorem sq_le_zero_iff (a b : ℝ) : (a - b) * (a - b) ≤ 0 ↔ a = b := by
  constructor
  · intro h; nlinarith [mul_self_nonneg (a - b), mul_self_eq_zero.1 (le_antisymm h (mul_self_nonneg _))]
  · intro h; simp [h]

/-! ### The arc macro -/

def arcCode (fin : Bool) : Stmt :=
  ifple PN PU
    (ifple PN PV (op (.const ARC 0))
      (seqs [ptrSubN JJ PU CC, matchTest PV JJ,
        ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))]))
    (ifple PN PV
      (seq (ptrSubN JJ PV CC)
        (if fin then loadIn ARC PU JJ else
          seq (matchTest PU JJ) (ifle T4 (op (.const ARC 0)) (loadIn ARC PU JJ))))
      (op (.const ARC 0)))

def arcCost (n : ℕ) : ℕ := 4 * n ^ 2 + 100 * n + 50

/-- Value hypotheses for the arc macro. -/
structure ArcOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Prop where
  zero : okR 0
  nat : ∀ k : ℕ, k ≤ n → okR (k : ℝ)
  diff : ∀ (i : Fin n) (j : ℕ), j ≤ n → okR (mateVal (M i) - j)
  sq : ∀ (i : Fin n) (j : ℕ), j ≤ n → okR ((mateVal (M i) - j) * (mateVal (M i) - j))
  a2 : ∀ i j, okR (A i j * A i j)
  ainv : ∀ i j, okR (1 / A i j)

theorem arcCode_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ) {u v : ℕ}
    (hu : u < 2 * n) (hv : v < 2 * n) (hU : σ.ptrs PU = u) (hV : σ.ptrs PV = v)
    {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : ArcOK okR A M) :
    ∃ σ', Runs okR okP (arcCode fin) σ σ' (arcCost n) ∧
      Fr [T1, T2, T3, T4, T5, ARC] [Q1, C1, Q2, C2, C3, JJ, CC] [] σ σ' ∧
      σ'.regs ARC = arcOf fin A M (vof u hu) (vof v hv) := by
  obtain ⟨hZ, hone, hn, h2n⟩ := hctx
  have hctx : Ctx n σ := ⟨hZ, hone, hn, h2n⟩
  by_cases hun : n ≤ u
  · have c1 : σ.ptrs PN ≤ σ.ptrs PU := by rw [hn, hU]; exact_mod_cast hun
    have hvu : vof u hu = .inr ⟨u - n, by omega⟩ := vof_ge u hu hun
    by_cases hvn : n ≤ v
    · have c2 : σ.ptrs PN ≤ σ.ptrs PV := by rw [hn, hV]; exact_mod_cast hvn
      have r := Runs.const (okR := okR) (okP := okP) (d := ARC) (c := 0) (σ := σ) hok.zero
      have h := Runs.ifpleT (b := ifple PN PV
          (seq (ptrSubN JJ PV CC)
            (if fin then loadIn ARC PU JJ else
              seq (matchTest PU JJ) (ifle T4 (op (.const ARC 0)) (loadIn ARC PU JJ))))
          (op (.const ARC 0))) c1
        (Runs.ifpleT (b := seqs [ptrSubN JJ PU CC, matchTest PV JJ,
          ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))]) c2 r)
      refine ⟨_, h.mono (by unfold arcCost; omega), (Fr.setReg σ ARC 0).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
        (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      rw [vof_ge v hv hvn, hvu]
      cases fin <;> simp [arcOf, phaseArc, finalArc]
    · have c2 : ¬ σ.ptrs PN ≤ σ.ptrs PV := by rw [hn, hV]; exact_mod_cast hvn
      have hvv : vof v hv = .inl ⟨v, by omega⟩ := vof_lt v hv (by omega)
      obtain ⟨σ1, r1, f1, e1⟩ := ptrSubN_spec (okR := okR) (okP := okP) (q := JJ) (s := PU)
        (c := CC) (by decide) (by decide) (by decide) hZ hn hU hun hP (by nlinarith)
      have hctx1 := hctx.of_fr f1 (by decide) (by decide)
      have hV1 : σ1.ptrs PV = v := by rw [f1.ptrs _ (by decide)]; exact hV
      have hJ1 : σ1.ptrs JJ = ((u - n : ℕ) : ℤ) := by rw [e1]; push_cast [hun]; ring
      have hM1 := hM.of_fr f1 (by decide) (by simp)
      have hmate : arr σ1 kMATE v = mateVal (M ⟨v, by omega⟩) := hM1 ⟨v, by omega⟩
      obtain ⟨σ2, r2, f2, e2⟩ := matchTest_spec (okR := okR) (okP := okP) (i := PV) (j := JJ)
        (by decide) (by decide) hctx1 hV1 hJ1 (by omega) hP hPB (by omega)
        (fun k hk => hok.nat k (by omega)) (by rw [hmate]; exact hok.diff _ _ (by omega))
        (by rw [hmate]; exact hok.sq _ _ (by omega))
      rw [hmate] at e2
      have hctx2 := hctx1.of_fr f2 (by decide) (by decide)
      have hA2 : Inp A σ2 := (hA.of_fr f1).of_fr f2
      by_cases heq : M ⟨v, by omega⟩ = some ⟨u - n, by omega⟩
      · have c3 : σ2.regs T4 ≤ 0 := by
          rw [e2, sq_le_zero_iff]; exact (mateVal_eq_iff _ ⟨u - n, by omega⟩).2 heq
        have hV2 : σ2.ptrs PV = v := by rw [f2.ptrs _ (by decide)]; exact hV1
        have hJ2 : σ2.ptrs JJ = ((u - n : ℕ) : ℤ) := by rw [f2.ptrs _ (by decide)]; exact hJ1
        obtain ⟨σ3, r3, f3, e3⟩ := loadIn_spec (okR := okR) (okP := okP) (d := T1) (i := PV) (j := JJ)
          (by decide) (by decide) hctx2.1 hctx2.2.2.1 hV2 hJ2 hP (by nlinarith)
        have hA3 : σ3.regs T1 = A ⟨v, by omega⟩ ⟨u - n, by omega⟩ := by
          rw [e3]; exact hA2 ⟨v, by omega⟩ ⟨u - n, by omega⟩
        have hone3 : σ3.regs ONE = 1 := by rw [f3.regs _ (by decide)]; exact hctx2.2.1
        obtain ⟨σ4, r4, f4, e4⟩ := safeInv_spec (okR := okR) (okP := okP) (d := ARC) (x := T1)
          (by decide) (by decide) hone3 (by decide) hok.zero (by rw [hA3]; exact hok.a2 _ _)
          (by rw [hA3]; exact hok.ainv _ _)
        have h := Runs.ifpleT (b := ifple PN PV
            (seq (ptrSubN JJ PV CC)
              (if fin then loadIn ARC PU JJ else
                seq (matchTest PU JJ) (ifle T4 (op (.const ARC 0)) (loadIn ARC PU JJ))))
            (op (.const ARC 0))) c1
          (Runs.ifpleF (a := op (.const ARC 0)) c2 (Runs.seqs_cons r1 (Runs.seqs_cons r2
            (Runs.seqs_cons (Runs.ifleT (r := T4) (b := op (.const ARC 0)) c3 (Runs.seq r3 r4))
              Runs.seqs_nil))))
        refine ⟨_, h.mono (by unfold arcCost; nlinarith), ((((f1.trans f2).trans f3).trans f4).mono
          (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))), ?_⟩
        rw [e4, hA3, hvv, hvu]
        cases fin <;> simp [arcOf, phaseArc, finalArc, heq]
      · have c3 : ¬ σ2.regs T4 ≤ 0 := by
          rw [e2, sq_le_zero_iff]; exact fun h => heq ((mateVal_eq_iff _ ⟨u - n, by omega⟩).1 h)
        have r3 := Runs.const (okR := okR) (okP := okP) (d := ARC) (c := 0) (σ := σ2) hok.zero
        have h := Runs.ifpleT (b := ifple PN PV
            (seq (ptrSubN JJ PV CC)
              (if fin then loadIn ARC PU JJ else
                seq (matchTest PU JJ) (ifle T4 (op (.const ARC 0)) (loadIn ARC PU JJ))))
            (op (.const ARC 0))) c1
          (Runs.ifpleF (a := op (.const ARC 0)) c2 (Runs.seqs_cons r1 (Runs.seqs_cons r2
            (Runs.seqs_cons (Runs.ifleF (r := T4) (a := seq (loadIn T1 PV JJ) (safeInv ARC T1)) c3 r3)
              Runs.seqs_nil))))
        refine ⟨_, h.mono (by unfold arcCost; nlinarith), (((f1.trans f2).trans (Fr.setReg σ2 ARC 0)).mono
          (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))), ?_⟩
        simp only [update_self]
        rw [hvv, hvu]
        cases fin <;> simp [arcOf, phaseArc, finalArc, heq]
  · have c1 : ¬ σ.ptrs PN ≤ σ.ptrs PU := by rw [hn, hU]; exact_mod_cast hun
    have hvu : vof u hu = .inl ⟨u, by omega⟩ := vof_lt u hu (by omega)
    by_cases hvn : n ≤ v
    · have c2 : σ.ptrs PN ≤ σ.ptrs PV := by rw [hn, hV]; exact_mod_cast hvn
      have hvv : vof v hv = .inr ⟨v - n, by omega⟩ := vof_ge v hv hvn
      obtain ⟨σ1, r1, f1, e1⟩ := ptrSubN_spec (okR := okR) (okP := okP) (q := JJ) (s := PV)
        (c := CC) (by decide) (by decide) (by decide) hZ hn hV hvn hP (by nlinarith)
      have hctx1 := hctx.of_fr f1 (by decide) (by decide)
      have hU1 : σ1.ptrs PU = u := by rw [f1.ptrs _ (by decide)]; exact hU
      have hJ1 : σ1.ptrs JJ = ((v - n : ℕ) : ℤ) := by rw [e1]; push_cast [hvn]; ring
      have hA1 : Inp A σ1 := hA.of_fr f1
      cases fin with
      | true =>
        obtain ⟨σ3, r3, f3, e3⟩ := loadIn_spec (okR := okR) (okP := okP) (d := ARC) (i := PU)
          (j := JJ) (by decide) (by decide) hctx1.1 hctx1.2.2.1 hU1 hJ1 hP (by nlinarith)
        have h := Runs.ifpleF (a := ifple PN PV (op (.const ARC 0))
            (seqs [ptrSubN JJ PU CC, matchTest PV JJ,
              ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))])) c1
          (Runs.ifpleT (b := op (.const ARC 0)) c2 (Runs.seq r1 r3))
        refine ⟨_, h.mono (by unfold arcCost; nlinarith), ((f1.trans f3).mono
          (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))), ?_⟩
        rw [e3, hA1 ⟨u, by omega⟩ ⟨v - n, by omega⟩, hvv, hvu]
        simp [arcOf, finalArc]
      | false =>
        have hM1 := hM.of_fr f1 (by decide) (by simp)
        have hmate : arr σ1 kMATE u = mateVal (M ⟨u, by omega⟩) := hM1 ⟨u, by omega⟩
        obtain ⟨σ2, r2, f2, e2⟩ := matchTest_spec (okR := okR) (okP := okP) (i := PU) (j := JJ)
          (by decide) (by decide) hctx1 hU1 hJ1 (by omega) hP hPB (by omega)
          (fun k hk => hok.nat k (by omega)) (by rw [hmate]; exact hok.diff _ _ (by omega))
          (by rw [hmate]; exact hok.sq _ _ (by omega))
        rw [hmate] at e2
        have hctx2 := hctx1.of_fr f2 (by decide) (by decide)
        have hA2 : Inp A σ2 := hA1.of_fr f2
        by_cases heq : M ⟨u, by omega⟩ = some ⟨v - n, by omega⟩
        · have c3 : σ2.regs T4 ≤ 0 := by
            rw [e2, sq_le_zero_iff]; exact (mateVal_eq_iff _ ⟨v - n, by omega⟩).2 heq
          have r3 := Runs.const (okR := okR) (okP := okP) (d := ARC) (c := 0) (σ := σ2) hok.zero
          have h := Runs.ifpleF (a := ifple PN PV (op (.const ARC 0))
              (seqs [ptrSubN JJ PU CC, matchTest PV JJ,
                ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))])) c1
            (Runs.ifpleT (b := op (.const ARC 0)) c2 (Runs.seq r1 (Runs.seq r2
              (Runs.ifleT (r := T4) (b := loadIn ARC PU JJ) c3 r3))))
          refine ⟨_, h.mono (by unfold arcCost; nlinarith), (((f1.trans f2).trans (Fr.setReg σ2 ARC 0)).mono
            (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))), ?_⟩
          simp only [update_self]
          rw [hvv, hvu]
          simp [arcOf, phaseArc, heq]
        · have c3 : ¬ σ2.regs T4 ≤ 0 := by
            rw [e2, sq_le_zero_iff]; exact fun h => heq ((mateVal_eq_iff _ ⟨v - n, by omega⟩).1 h)
          have hU2 : σ2.ptrs PU = u := by rw [f2.ptrs _ (by decide)]; exact hU1
          have hJ2 : σ2.ptrs JJ = ((v - n : ℕ) : ℤ) := by rw [f2.ptrs _ (by decide)]; exact hJ1
          obtain ⟨σ3, r3, f3, e3⟩ := loadIn_spec (okR := okR) (okP := okP) (d := ARC) (i := PU)
            (j := JJ) (by decide) (by decide) hctx2.1 hctx2.2.2.1 hU2 hJ2 hP (by nlinarith)
          have h := Runs.ifpleF (a := ifple PN PV (op (.const ARC 0))
              (seqs [ptrSubN JJ PU CC, matchTest PV JJ,
                ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))])) c1
            (Runs.ifpleT (b := op (.const ARC 0)) c2 (Runs.seq r1 (Runs.seq r2
              (Runs.ifleF (r := T4) (a := op (.const ARC 0)) c3 r3))))
          refine ⟨_, h.mono (by unfold arcCost; nlinarith), (((f1.trans f2).trans f3).mono
            (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))), ?_⟩
          rw [e3, hA2 ⟨u, by omega⟩ ⟨v - n, by omega⟩, hvv, hvu]
          simp [arcOf, phaseArc, heq]
    · have c2 : ¬ σ.ptrs PN ≤ σ.ptrs PV := by rw [hn, hV]; exact_mod_cast hvn
      have r := Runs.const (okR := okR) (okP := okP) (d := ARC) (c := 0) (σ := σ) hok.zero
      have h := Runs.ifpleF (a := ifple PN PV (op (.const ARC 0))
            (seqs [ptrSubN JJ PU CC, matchTest PV JJ,
              ifle T4 (seq (loadIn T1 PV JJ) (safeInv ARC T1)) (op (.const ARC 0))])) c1
          (Runs.ifpleF (a := seq (ptrSubN JJ PV CC)
            (if fin then loadIn ARC PU JJ else
              seq (matchTest PU JJ) (ifle T4 (op (.const ARC 0)) (loadIn ARC PU JJ)))) c2 r)
      refine ⟨_, h.mono (by unfold arcCost; omega), (Fr.setReg σ ARC 0).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
        (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      rw [vof_lt v hv (by omega), hvu]
      cases fin <;> simp [arcOf, phaseArc, finalArc]

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_round =====
section

/-!
RAMSCALE: one synchronous Bellman–Ford round (`bfRound (vlist n) (arcOf fin A M) k`) on the
arrays `D` (values), `ND` (new values), `LEV` (levels).
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

abbrev T6 : ℕ := 216
abbrev T7 : ℕ := 217
abbrev T8 : ℕ := 218
abbrev T9 : ℕ := 219
abbrev K1 : ℕ := 230
abbrev LK : ℕ := 223

/-! ### Array helpers -/

theorem arr_store_same (σ : St) (k e : ℕ) (x : ℝ) :
    arr ⟨σ.regs, σ.ptrs, update σ.mem (addr k e) x⟩ k e = x := by simp [arr]

theorem arr_upd (m : ℤ → ℝ) (k e k' e' : ℕ) (x : ℝ) (hk : k < 64) (hk' : k' < 64) :
    update m (addr k e) x (addr k' e') = if k' = k ∧ e' = e then x else m (addr k' e') := by
  by_cases h : k' = k ∧ e' = e
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, update_of_ne (addr_ne_of_ne hk' hk (by omega))]

/-- A vertex-indexed array. -/
def RepV {n : ℕ} (k : ℕ) (f : Vertex n → ℝ) (σ : St) : Prop := ∀ w, arr σ k (vidx w) = f w

theorem RepV.of_fr {n k : ℕ} {f : Vertex n → ℝ} {rs ps ks σ σ'} (h : RepV k f σ)
    (hf : Fr rs ps ks σ σ') (hk : k < 64) (hks : ∀ k' ∈ ks, k' < 64 ∧ k' ≠ k) : RepV k f σ' :=
  fun w => by rw [hf.arr hk hks]; exact h w

/-- Loop start: `ptrs i := 0`. -/
theorem Runs.pset0 {i : ℕ} {σ : St} (h0 : okP 0) :
    Runs okR okP (.op (.pset i 0)) σ ⟨σ.regs, update σ.ptrs i 0, σ.mem⟩ 1 := Runs.pset h0

theorem Fr.setPtr (σ : St) (p : ℕ) (z : ℤ) : Fr [] [p] [] σ ⟨σ.regs, update σ.ptrs p z, σ.mem⟩ :=
  ⟨fun _ _ => rfl, fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; simp [update_of_ne hq],
   fun _ _ => rfl⟩

theorem Fr.setPtrUpd {rs ps ks σ σ'} (h : Fr rs ps ks σ σ') (p : ℕ) (z : ℤ) :
    Fr rs (ps ++ [p]) ks σ ⟨σ'.regs, update σ'.ptrs p z, σ'.mem⟩ :=
  (h.trans (Fr.setPtr σ' p z)).mono (by simp) (List.Subset.refl _) (by simp)

/-! ### R1: `ND := D` -/

def copyBody (src dst : ℕ) : Stmt := seq (loadArr T6 src PV) (storeArr dst PV T6)

theorem copyBody_spec {src dst : ℕ} (hs : src < 64) (hd : dst < 64) {n : ℕ} {σ : St}
    (hctx : Ctx n σ) {V : ℕ} (hV : σ.ptrs PV = V) (hVn : V < 2 * n) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) :
    ∃ σ', Runs okR okP (copyBody src dst) σ σ' (134 * V + 8) ∧ Fr [T6] [Q1, C1] [dst] σ σ' ∧
      σ'.mem = update σ.mem (addr dst V) (arr σ src V) := by
  obtain ⟨σ1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := src) (e := PV)
    (by decide) hV hctx.1 hP (by nlinarith)
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := storeArr_spec (okR := okR) (okP := okP) (k := dst) (e := PV) (r := T6)
    (by decide) (σ := σ1) (by rw [f1.ptrs _ (by decide)]; exact hV) hctx1.1 hP (by nlinarith)
  refine ⟨σ2, (Runs.seq r1 r2).mono (by omega), (f1.trans f2).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
  rw [e2, e1]
  funext a
  simp only [update_apply]
  split_ifs <;> simp [f1.mem a (by simp)]

def copyLoop (src dst : ℕ) : Stmt := seq (op (.pset PV 0)) (forUp PV P2N (copyBody src dst))

theorem copyLoop_spec {src dst : ℕ} (hs : src < 64) (hd : dst < 64) (hsd : src ≠ dst) {n : ℕ}
    {σ : St} (hctx : Ctx n σ) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) :
    ∃ σ', Runs okR okP (copyLoop src dst) σ σ' (2 * n * (268 * n + 11) + 2) ∧
      Fr [T6] [Q1, C1, PV] [dst] σ σ' ∧
      ∀ e, arr σ' dst e = if e < 2 * n then arr σ src e else arr σ dst e := by
  have h0 := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr [T6] [Q1, C1, PV] [dst] σ x ∧
    ∀ e, arr x dst e = if e < j then arr σ src e else arr σ dst e
  have hJ0 : J 0 σ0 := ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    fun e => by simp [σ0, arr]⟩
  obtain ⟨y, hy, ⟨-, fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV) (hi := P2N)
    (body := copyBody src dst) 0 (2 * n) (134 * (2 * n) + 8) J
    (by
      intro j hj x ⟨hc, hf, he⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1⟩ := copyBody_spec (okR := okR) (okP := okP) hs hd hc
        (V := j) (by simpa using hxi) hj hP hPB
      refine ⟨x1, r1.mono (by omega), by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PV _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PV _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun e => ?_⟩
      show x1.mem (addr dst e) = _
      rw [e1, arr_upd _ _ _ _ _ _ hd hd]
      have hsrc : arr x src j = arr σ src j := hf.arr hs (by simp; omega) j
      by_cases hej : e = j
      · subst hej; simp [hsrc]
      · rw [if_neg (by omega)]
        have := he e; simp only [arr] at this; rw [this]
        by_cases h : e < j
        · rw [if_pos h, if_pos (by omega)]; rfl
        · rw [if_neg h, if_neg (by omega)]; rfl)
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ PV by decide), hctx.2.2.2])
  exact ⟨y, (Runs.seq h0 hy).mono (by nlinarith), fy, ey⟩

/-! ### R2: relaxation of all arcs -/

def relaxBody (fin : Bool) : Stmt :=
  seqs [arcCode fin, loadArr T6 kD PU, op (.mul T7 T6 ARC), loadArr T8 kND PV,
    op (.sub T9 T7 T8), ifle T9 .skip (storeArr kND PV T7)]

def relaxCost (n : ℕ) : ℕ := arcCost n + 450 * n + 30

theorem relaxBody_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ)
    (hD : RepV kD d σ) {u v : ℕ} (hu : u < 2 * n) (hv : v < 2 * n) (hU : σ.ptrs PU = u)
    (hV : σ.ptrs PV = v) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    (hok : ArcOK okR A M)
    (hprod : okR (d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv)))
    (hdiff : okR (d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv) - arr σ kND v)) :
    ∃ σ', Runs okR okP (relaxBody fin) σ σ' (relaxCost n) ∧
      Fr [T1, T2, T3, T4, T5, ARC, T6, T7, T8, T9] [Q1, C1, Q2, C2, C3, JJ, CC] [kND] σ σ' ∧
      σ'.mem = update σ.mem (addr kND v)
        (max (arr σ kND v) (d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv))) := by
  obtain ⟨σ1, r1, f1, e1⟩ := arcCode_spec fin hctx hA hM hu hv hU hV hP hPB hok
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  have hU1 : σ1.ptrs PU = u := by rw [f1.ptrs _ (by decide)]; exact hU
  have hV1 : σ1.ptrs PV = v := by rw [f1.ptrs _ (by decide)]; exact hV
  obtain ⟨σ2, r2, f2, e2⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := PU)
    (by decide) hU1 hctx1.1 hP (by nlinarith)
  have hD1 : arr σ1 kD u = d (vof u hu) := by
    rw [f1.arr (by decide) (by simp)]; have := hD (vof u hu); rwa [vidx_vof] at this
  have r3 := Runs.mul (okR := okR) (okP := okP) (d := T7) (i := T6) (j := ARC) (σ := σ2) (by
    rw [e2, f2.regs _ (by decide), e1, hD1]; exact hprod)
  set σ3 : St := ⟨update σ2.regs T7 (σ2.regs T6 * σ2.regs ARC), σ2.ptrs, σ2.mem⟩
  have f3 : Fr [T7] [] [] σ2 σ3 := Fr.setReg σ2 T7 _
  have hctx3 := ((hctx1.of_fr f2 (by decide) (by decide))).of_fr f3 (by decide) (by decide)
  have hV3 : σ3.ptrs PV = v := by rw [f3.ptrs _ (by decide), f2.ptrs _ (by decide)]; exact hV1
  obtain ⟨σ4, r4, f4, e4⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T8) (k := kND) (e := PV)
    (by decide) hV3 hctx3.1 hP (by nlinarith)
  have hT7 : σ4.regs T7 = d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv) := by
    rw [f4.regs _ (by decide)]; simp only [σ3, update_self]
    rw [e2, f2.regs _ (by decide), e1, hD1]
  have hND : arr σ3 kND v = arr σ kND v := by
    rw [f3.arr (by decide) (by simp), f2.arr (by decide) (by simp), f1.arr (by decide) (by simp)]
  have r5 := Runs.sub (okR := okR) (okP := okP) (d := T9) (i := T7) (j := T8) (σ := σ4) (by
    rw [hT7, e4, hND]; exact hdiff)
  set σ5 : St := ⟨update σ4.regs T9 (σ4.regs T7 - σ4.regs T8), σ4.ptrs, σ4.mem⟩
  have f5 : Fr [T9] [] [] σ4 σ5 := Fr.setReg σ4 T9 _
  have F := (((f1.trans f2).trans f3).trans f4).trans f5
  have hmem5 : σ5.mem = σ.mem := by
    funext a; exact F.mem a (by simp)
  have hctx5 := ((hctx3.of_fr f4 (by decide) (by decide))).of_fr f5 (by decide) (by decide)
  have hT9 : σ5.regs T9 = d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv) - arr σ kND v := by
    simp only [σ5, update_self]; rw [hT7, e4, hND]
  by_cases hc : σ5.regs T9 ≤ 0
  · have h := Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
      (Runs.seqs_cons r5 (Runs.seqs_cons (Runs.ifleT (r := T9) (b := storeArr kND PV T7) hc
        Runs.skip) Runs.seqs_nil)))))
    refine ⟨σ5, h.mono (by unfold relaxCost; nlinarith), F.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
    rw [hmem5, hT9] at *
    rw [max_eq_left (by linarith)]
    funext a; by_cases ha : a = addr kND v
    · subst ha; simp [arr]
    · simp [update_of_ne ha]
  · have hV5 : σ5.ptrs PV = v := by
      rw [f5.ptrs _ (by decide), f4.ptrs _ (by decide)]; exact hV3
    obtain ⟨σ6, r6, f6, e6⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kND) (e := PV)
      (r := T7) (by decide) hV5 hctx5.1 hP (by nlinarith)
    have h := Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
      (Runs.seqs_cons r5 (Runs.seqs_cons (Runs.ifleF (r := T9) (a := .skip) hc r6)
        Runs.seqs_nil)))))
    refine ⟨σ6, h.mono (by unfold relaxCost; nlinarith), (F.trans f6).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
      (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
    rw [e6, hmem5]
    have hT75 : σ5.regs T7 = d (vof u hu) * arcOf fin A M (vof u hu) (vof v hv) := by
      rw [f5.regs _ (by decide)]; exact hT7
    rw [hT75, max_eq_right (by rw [hT9] at hc; linarith)]

/-- Running maximum after the first `u` vertices of `vlist n`. -/
noncomputable def mfold {n : ℕ} (d : Vertex n → ℝ) (a : Vertex n → Vertex n → ℝ) (u : ℕ)
    (x : Vertex n) : ℝ :=
  maxFold ((vlist n).take u) (fun w => d w * a w x) (d x)

theorem mfold_succ {n : ℕ} (d : Vertex n → ℝ) (a : Vertex n → Vertex n → ℝ) (u : ℕ)
    (hu : u < 2 * n) (x : Vertex n) :
    mfold d a (u + 1) x = max (mfold d a u x) (d (vof u hu) * a (vof u hu) x) := by
  unfold mfold
  rw [maxFold_take_succ _ _ _ _ (by rw [vlist_length]; exact hu)]; rfl

theorem mfold_zero {n : ℕ} (d : Vertex n → ℝ) (a : Vertex n → Vertex n → ℝ) (x : Vertex n) :
    mfold d a 0 x = d x := by simp [mfold, maxFold]

theorem mfold_full {n : ℕ} (d : Vertex n → ℝ) (a : Vertex n → Vertex n → ℝ) (x : Vertex n) :
    mfold d a (2 * n) x = maxFold (vlist n) (fun w => d w * a w x) (d x) := by
  unfold mfold; rw [← vlist_length, List.take_length]

/-- Value hypotheses of one round. -/
structure RoundOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n)
    (fin : Bool) (d : Vertex n → ℝ) : Prop where
  arc : ArcOK okR A M
  prod : ∀ w x, okR (d w * arcOf fin A M w x)
  diff : ∀ w x, okR (d w * arcOf fin A M w x - mfold d (arcOf fin A M) (vidx w) x)

def relaxInner (fin : Bool) : Stmt := seq (op (.pset PV 0)) (forUp PV P2N (relaxBody fin))

def rsR : List ℕ := [T1, T2, T3, T4, T5, ARC, T6, T7, T8, T9]
def psR : List ℕ := [Q1, C1, Q2, C2, C3, JJ, CC, PV]

theorem relaxInner_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ)
    (hD : RepV kD d σ) {u : ℕ} (hu : u < 2 * n) (hU : σ.ptrs PU = u)
    (hND : RepV kND (mfold d (arcOf fin A M) u) σ) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : RoundOK okR A M fin d) :
    ∃ σ', Runs okR okP (relaxInner fin) σ σ' (2 * n * (relaxCost n + 3) + 2) ∧
      Fr rsR psR [kND] σ σ' ∧ RepV kND (mfold d (arcOf fin A M) (u + 1)) σ' := by
  have h0 := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let a := arcOf fin A M
  let J : ℕ → St → Prop := fun j y => Fr rsR psR [kND] σ y ∧
    ∀ x, arr y kND (vidx x) = if vidx x < j then mfold d a (u + 1) x else mfold d a u x
  have hJ0 : J 0 σ0 := ⟨f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by simp [psR]) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun x => by
    simp only [Nat.not_lt_zero, if_false]; exact hND x⟩
  obtain ⟨y, hy, ⟨fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV) (hi := P2N)
    (body := relaxBody fin) 0 (2 * n) (relaxCost n) J
    (by
      intro j hj y ⟨hf, he⟩ hyi hyh
      have hctxy := hctx.of_fr hf (by decide) (by decide)
      have hUy : y.ptrs PU = u := by rw [hf.ptrs _ (by decide)]; exact hU
      have hDy : RepV kD d y := hD.of_fr hf (by decide) (by decide)
      have hNj : arr y kND j = mfold d a u (vof j hj) := by
        have := he (vof j hj); rw [vidx_vof] at this; rw [this, if_neg (lt_irrefl j)]
      obtain ⟨y1, r1, f1, e1⟩ := relaxBody_spec (okR := okR) (okP := okP) fin hctxy
        (hA.of_fr hf) (hM.of_fr hf (by decide) (by decide)) hDy hu hj hUy (by simpa using hyi) hP hPB
        hok.arc (hok.prod _ _) (by
          rw [hNj]; have := hok.diff (vof u hu) (vof j hj); rwa [vidx_vof] at this)
      refine ⟨y1, r1, by rw [f1.ptrs _ (by decide)]; exact hyi,
        by rw [f1.ptrs _ (by decide)]; exact hyh, okP_of hP (by omega) (by push_cast; nlinarith), ?_, ?_⟩
      · exact ((hf.trans f1).trans (Fr.setPtr y1 PV _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
      · intro x
        show y1.mem (addr kND (vidx x)) = _
        rw [e1, arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hx : vidx x = j
        · have hxv : x = vof j hj := vidx_inj (by rw [vidx_vof]; exact hx)
          subst hxv
          simp only [vidx_vof, and_self, if_true, lt_add_one]
          rw [hNj, mfold_succ d a u hu]
        · rw [if_neg (by omega)]
          have := he x; simp only [arr] at this; rw [this]
          by_cases h : vidx x < j
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)])
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ PV by decide), hctx.2.2.2])
  refine ⟨y, (Runs.seq h0 hy).mono (by nlinarith), fy, fun x => ?_⟩
  rw [ey x, if_pos (vidx_lt x)]

def relaxOuter (fin : Bool) : Stmt := seq (op (.pset PU 0)) (forUp PU P2N (relaxInner fin))

theorem relaxOuter_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {d : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ)
    (hD : RepV kD d σ) (hND : RepV kND d σ) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : RoundOK okR A M fin d) :
    ∃ σ', Runs okR okP (relaxOuter fin) σ σ' (2 * n * (2 * n * (relaxCost n + 3) + 5) + 2) ∧
      Fr rsR (psR ++ [PU]) [kND] σ σ' ∧
      RepV kND (fun x => maxFold (vlist n) (fun w => d w * arcOf fin A M w x) (d x)) σ' := by
  have h0 := Runs.pset0 (okR := okR) (okP := okP) (i := PU) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PU 0, σ.mem⟩
  have f0 : Fr [] [PU] [] σ σ0 := Fr.setPtr σ PU 0
  let J : ℕ → St → Prop := fun j y => Fr rsR (psR ++ [PU]) [kND] σ y ∧
    RepV kND (mfold d (arcOf fin A M) j) y
  have hJ0 : J 0 σ0 := ⟨f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by simp [psR]) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), fun x => by
    rw [mfold_zero]; exact hND x⟩
  obtain ⟨y, hy, ⟨fy, ey⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PU) (hi := P2N)
    (body := relaxInner fin) 0 (2 * n) (2 * n * (relaxCost n + 3) + 2) J
    (by
      intro j hj y ⟨hf, he⟩ hyi hyh
      obtain ⟨y1, r1, f1, e1⟩ := relaxInner_spec (okR := okR) (okP := okP) fin
        (hctx.of_fr hf (by decide) (by decide)) (hA.of_fr hf)
        (hM.of_fr hf (by decide) (by decide)) (hD.of_fr hf (by decide) (by decide)) hj
        (by simpa using hyi) he hP hPB hok
      refine ⟨y1, r1, by rw [f1.ptrs _ (by decide)]; exact hyi,
        by rw [f1.ptrs _ (by decide)]; exact hyh, okP_of hP (by omega) (by push_cast; nlinarith), ?_, ?_⟩
      · exact ((hf.trans f1).trans (Fr.setPtr y1 PU _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by simp [psR]) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
      · exact e1.of_fr (Fr.setPtr y1 PU _) (by decide) (by decide))
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ PU by decide), hctx.2.2.2])
  refine ⟨y, (Runs.seq h0 hy).mono (by nlinarith), fy, fun x => ?_⟩
  rw [ey x, mfold_full]

/-! ### R3: levels and `D := ND` -/

def levBody : Stmt :=
  seqs [loadArr T6 kD PV, loadArr T8 kND PV, op (.sub T9 T8 T6), ifle T9 .skip (storeArr kLEV PV K1),
    storeArr kD PV T8]

theorem levBody_spec {n : ℕ} {σ : St} (hctx : Ctx n σ) {v : ℕ} (hv : v < 2 * n)
    (hV : σ.ptrs PV = v) {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    (hdiff : okR (arr σ kND v - arr σ kD v)) :
    ∃ σ', Runs okR okP levBody σ σ' (600 * n + 30) ∧ Fr [T6, T8, T9] [Q1, C1] [kLEV, kD] σ σ' ∧
      σ'.mem = update (update σ.mem (addr kLEV v)
        (if arr σ kD v < arr σ kND v then σ.regs K1 else arr σ kLEV v)) (addr kD v) (arr σ kND v) := by
  obtain ⟨σ1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T6) (k := kD) (e := PV)
    (by decide) hV hctx.1 hP (by nlinarith)
  have hctx1 := hctx.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T8) (k := kND) (e := PV)
    (by decide) (σ := σ1) (by rw [f1.ptrs _ (by decide)]; exact hV) hctx1.1 hP (by nlinarith)
  have hT6 : σ2.regs T6 = arr σ kD v := by rw [f2.regs _ (by decide), e1]
  have hT8 : σ2.regs T8 = arr σ kND v := by rw [e2]; exact f1.arr (by decide) (by decide) v
  have r3 := Runs.sub (okR := okR) (okP := okP) (d := T9) (i := T8) (j := T6) (σ := σ2) (by
    rw [hT6, hT8]; exact hdiff)
  set σ3 : St := ⟨update σ2.regs T9 (σ2.regs T8 - σ2.regs T6), σ2.ptrs, σ2.mem⟩
  have f3 : Fr [T9] [] [] σ2 σ3 := Fr.setReg σ2 T9 _
  have F := (f1.trans f2).trans f3
  have hmem3 : σ3.mem = σ.mem := by funext a; exact F.mem a (by simp)
  have hctx3 := hctx.of_fr F (by decide) (by decide)
  have hV3 : σ3.ptrs PV = v := by rw [F.ptrs _ (by decide)]; exact hV
  have hK3 : σ3.regs K1 = σ.regs K1 := F.regs _ (by decide)
  have hT83 : σ3.regs T8 = arr σ kND v := by rw [f3.regs _ (by decide)]; exact hT8
  -- the conditional store
  have key : ∃ σ4, Runs okR okP (ifle T9 .skip (storeArr kLEV PV K1)) σ3 σ4 (67 * v + 6) ∧
      Fr [] [Q1, C1] [kLEV] σ3 σ4 ∧
      σ4.mem = update σ.mem (addr kLEV v)
        (if arr σ kD v < arr σ kND v then σ.regs K1 else arr σ kLEV v) := by
    by_cases hc : σ3.regs T9 ≤ 0
    · have hnl : ¬ arr σ kD v < arr σ kND v := by
        simp only [σ3, update_self, hT6, hT8] at hc; linarith
      refine ⟨σ3, (Runs.ifleT (b := storeArr kLEV PV K1) hc Runs.skip).mono (by omega),
        (Fr.refl σ3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
      rw [if_neg hnl, hmem3]; funext a
      by_cases ha : a = addr kLEV v
      · subst ha; simp [arr]
      · simp [update_of_ne ha]
    · have hl : arr σ kD v < arr σ kND v := by
        simp only [σ3, update_self, hT6, hT8] at hc; linarith
      obtain ⟨σ4, r4, f4, e4⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kLEV) (e := PV)
        (r := K1) (by decide) hV3 hctx3.1 hP (by nlinarith)
      exact ⟨σ4, (Runs.ifleF (a := .skip) hc r4).mono (by omega), f4, by rw [e4, hmem3, if_pos hl, hK3]⟩
  obtain ⟨σ4, r4, f4, e4⟩ := key
  have hctx4 := hctx3.of_fr f4 (by decide) (by decide)
  obtain ⟨σ5, r5, f5, e5⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kD) (e := PV) (r := T8)
    (by decide) (σ := σ4) (by rw [f4.ptrs _ (by decide)]; exact hV3) hctx4.1 hP (by nlinarith)
  have h := Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 Runs.seqs_nil))))
  refine ⟨σ5, h.mono (by nlinarith), ((F.trans f4).trans f5).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
  rw [e5, e4, f4.regs _ (by decide), hT83]

def levLoop : Stmt := seq (op (.pset PV 0)) (forUp PV P2N levBody)

theorem levLoop_spec {n : ℕ} {d d' lv : Vertex n → ℝ} {σ : St} (hctx : Ctx n σ)
    (hD : RepV kD d σ) (hND : RepV kND d' σ) (hL : RepV kLEV lv σ) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hdiff : ∀ x, okR (d' x - d x)) :
    ∃ σ', Runs okR okP levLoop σ σ' (2 * n * (600 * n + 33) + 2) ∧
      Fr [T6, T8, T9] [Q1, C1, PV] [kLEV, kD] σ σ' ∧ RepV kD d' σ' ∧
      RepV kLEV (fun x => if d x < d' x then σ.regs K1 else lv x) σ' := by
  have h0 := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j y => Fr [T6, T8, T9] [Q1, C1, PV] [kLEV, kD] σ y ∧
    (∀ x, arr y kD (vidx x) = if vidx x < j then d' x else d x) ∧
    (∀ x, arr y kLEV (vidx x) = if vidx x < j then (if d x < d' x then σ.regs K1 else lv x) else lv x)
  have hJ0 : J 0 σ0 := ⟨f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    fun x => by simp only [Nat.not_lt_zero, if_false]; exact hD x,
    fun x => by simp only [Nat.not_lt_zero, if_false]; exact hL x⟩
  obtain ⟨y, hy, ⟨fy, eD, eL⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := P2N) (body := levBody) 0 (2 * n) (600 * n + 30) J
    (by
      intro j hj y ⟨hf, hd, hl⟩ hyi hyh
      have hctxy := hctx.of_fr hf (by decide) (by decide)
      have hNj : arr y kND j = d' (vof j hj) := by
        rw [hf.arr (by decide) (by decide)]; have := hND (vof j hj); rwa [vidx_vof] at this
      have hDj : arr y kD j = d (vof j hj) := by
        have := hd (vof j hj); rw [vidx_vof] at this; rw [this, if_neg (lt_irrefl j)]
      have hLj : arr y kLEV j = lv (vof j hj) := by
        have := hl (vof j hj); rw [vidx_vof] at this; rw [this, if_neg (lt_irrefl j)]
      obtain ⟨y1, r1, f1, e1⟩ := levBody_spec (okR := okR) (okP := okP) hctxy hj
        (by simpa using hyi) hP hPB (by rw [hNj, hDj]; exact hdiff _)
      have hK : y.regs K1 = σ.regs K1 := hf.regs _ (by decide)
      refine ⟨y1, r1, by rw [f1.ptrs _ (by decide)]; exact hyi,
        by rw [f1.ptrs _ (by decide)]; exact hyh, okP_of hP (by omega) (by push_cast; nlinarith),
        ((hf.trans f1).trans (Fr.setPtr y1 PV _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, ?_⟩
      · intro x
        show y1.mem (addr kD (vidx x)) = _
        rw [e1, arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hx : vidx x = j
        · have hxv : x = vof j hj := vidx_inj (by rw [vidx_vof]; exact hx)
          subst hxv
          rw [if_pos ⟨rfl, vidx_vof _ _⟩, if_pos (by rw [vidx_vof]; omega)]; exact hNj
        · rw [if_neg (by omega), update_of_ne (addr_ne_of_ne (by decide) (by decide)
            (Or.inl (by decide)))]
          have := hd x; simp only [arr] at this; rw [this]
          by_cases h : vidx x < j
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      · intro x
        show y1.mem (addr kLEV (vidx x)) = _
        rw [e1, update_of_ne (addr_ne_of_ne (by decide) (by decide) (Or.inl (by decide))),
          arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hx : vidx x = j
        · have hxv : x = vof j hj := vidx_inj (by rw [vidx_vof]; exact hx)
          subst hxv
          rw [hDj, hNj, hK, hLj]
          simp [vidx_vof]
        · rw [if_neg (by simp [hx])]
          have := hl x; simp only [arr] at this; rw [this]
          by_cases h : vidx x < j
          · simp [h, show vidx x < j + 1 by omega]
          · simp [h, show ¬ vidx x < j + 1 by omega])
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ PV by decide), hctx.2.2.2])
  refine ⟨y, (Runs.seq h0 hy).mono (by nlinarith), fy, fun x => ?_, fun x => ?_⟩
  · rw [eD x, if_pos (vidx_lt x)]
  · rw [eL x, if_pos (vidx_lt x)]

/-! ### The round -/

def bfRoundCode (fin : Bool) : Stmt :=
  seqs [ptrToReal K1 LK CC, op (.add K1 K1 ONE), copyLoop kD kND, relaxOuter fin, levLoop]

def roundCost (n : ℕ) : ℕ := 2 * n * (2 * n * (relaxCost n + 3) + 5) + 2000 * n ^ 2 + 4000 * n + 100

def rsRound : List ℕ := rsR ++ [K1]
def psRound : List ℕ := psR ++ [PU]

/-- Value hypotheses of a round from `st`. -/
structure BFOK (okR : ℝ → Prop) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n)
    (fin : Bool) (k : ℕ) (st : (Vertex n → ℝ) × (Vertex n → ℕ)) : Prop where
  round : RoundOK okR A M fin st.1
  nat : ∀ j : ℕ, j ≤ k + 1 → okR (j : ℝ)
  diff : ∀ x, okR ((bfRound (vlist n) (arcOf fin A M) k st).1 x - st.1 x)

theorem bfRoundCode_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {st : (Vertex n → ℝ) × (Vertex n → ℕ)} {k : ℕ} {σ : St} (hctx : Ctx n σ) (hA : Inp A σ)
    (hM : RepMate kMATE M σ) (hD : RepV kD st.1 σ) (hL : RepV kLEV (fun x => (st.2 x : ℝ)) σ)
    (hK : σ.ptrs LK = k) (hk : k ≤ 2 * n) {PB : ℕ} (hP : PtrOK okP PB)
    (hPB : 64 * (n + 2) ^ 2 ≤ PB) (hok : BFOK okR A M fin k st) :
    ∃ σ', Runs okR okP (bfRoundCode fin) σ σ' (roundCost n) ∧
      Fr rsRound psRound [kD, kND, kLEV] σ σ' ∧
      RepV kD (bfRound (vlist n) (arcOf fin A M) k st).1 σ' ∧
      RepV kLEV (fun x => ((bfRound (vlist n) (arcOf fin A M) k st).2 x : ℝ)) σ' := by
  obtain ⟨hZ, hone, hn, h2n⟩ := hctx
  have hctx : Ctx n σ := ⟨hZ, hone, hn, h2n⟩
  have r1 := ptrToReal_spec (okR := okR) (okP := okP) (r := K1) (e := LK) (c := CC) (by decide)
    (by decide) (σ := σ) hK hZ hone hP (by nlinarith) (fun j hj => hok.nat j (by omega))
  set σ1 : St := ⟨update σ.regs K1 (k : ℝ), update σ.ptrs CC 0, σ.mem⟩
  have f1 : Fr [K1] [CC] [] σ σ1 := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [σ1, update_of_ne hr],
    fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; simp [σ1, update_of_ne hp],
    fun _ _ => rfl⟩
  have r2 := Runs.add (okR := okR) (okP := okP) (d := K1) (i := K1) (j := ONE) (σ := σ1) (by
    simp only [σ1, update_self, update_of_ne (show ONE ≠ K1 by decide), hone]
    exact_mod_cast hok.nat (k + 1) le_rfl)
  set σ2 : St := ⟨update σ1.regs K1 (σ1.regs K1 + σ1.regs ONE), σ1.ptrs, σ1.mem⟩
  have f2 := f1.trans (Fr.setReg σ1 K1 (σ1.regs K1 + σ1.regs ONE))
  have hK2 : σ2.regs K1 = ((k + 1 : ℕ) : ℝ) := by
    simp only [σ2, σ1, update_self, update_of_ne (show ONE ≠ K1 by decide), hone]; push_cast; ring
  have hctx2 := hctx.of_fr f2 (by decide) (by decide)
  obtain ⟨σ3, r3, f3, e3⟩ := copyLoop_spec (okR := okR) (okP := okP) (src := kD) (dst := kND)
    (by decide) (by decide) (by decide) hctx2 hP hPB
  have F3 := f2.trans f3
  have hctx3 := hctx.of_fr F3 (by decide) (by decide)
  have hD3 : RepV kD st.1 σ3 := hD.of_fr F3 (by decide) (by decide)
  have hND3 : RepV kND st.1 σ3 := fun x => by
    rw [e3, if_pos (vidx_lt x)]; exact (hD.of_fr f2 (by decide) (by decide)) x
  obtain ⟨σ4, r4, f4, e4⟩ := relaxOuter_spec (okR := okR) (okP := okP) fin hctx3 (hA.of_fr F3)
    (hM.of_fr F3 (by decide) (by decide)) hD3 hND3 hP hPB hok.round
  have F4 := F3.trans f4
  have hctx4 := hctx.of_fr F4 (by decide) (by decide)
  obtain ⟨σ5, r5, f5, e5D, e5L⟩ := levLoop_spec (okR := okR) (okP := okP) (d := st.1)
    (lv := fun x => (st.2 x : ℝ)) hctx4 (hD.of_fr F4 (by decide) (by decide)) e4
    (hL.of_fr F4 (by decide) (by decide)) hP hPB (fun x => hok.diff x)
  have hK4 : σ4.regs K1 = ((k + 1 : ℕ) : ℝ) := by
    rw [f4.regs _ (by decide), f3.regs _ (by decide), hK2]
  have h := Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons r3 (Runs.seqs_cons r4
    (Runs.seqs_cons r5 Runs.seqs_nil))))
  refine ⟨σ5, h.mono (by unfold roundCost; nlinarith), (F4.trans f5).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega)))
    (by simp [psRound, psR]) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), e5D, fun x => ?_⟩
  rw [e5L x, hK4]
  simp only [bfRound]
  split_ifs <;> simp

end SC
end DetPermanentApprox.RAM

end

-- ===== Sol_RAMSCALE_bf =====
section

/-!
RAMSCALE: initialization and the full Bellman–Ford run (`2n` rounds) of phase A.
-/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function
open DetPermanentApprox.Main DetPermanentApprox.Alg DetPermanentApprox.Alg.SCM

namespace SC

variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- Initial values: phase sources (free rows) or all rows. -/
noncomputable def initOf {n : ℕ} (fin : Bool) (M : RowMate n) : Vertex n → ℝ :=
  if fin then finalInit else phaseInit M

/-- `T3 := 0`; `D[v] := init v`; `LEV[v] := 0`. -/
def initBody (fin : Bool) : Stmt :=
  seqs [op (.const T3 0),
    ifple PN PV (storeArr kD PV T3)
      (if fin then storeArr kD PV ONE else
        seqs [loadArr T1 kMATE PV, op (.add T2 T1 ONE),
          ifle T2 (storeArr kD PV ONE) (storeArr kD PV T3)]),
    storeArr kLEV PV T3]

theorem initBody_spec (fin : Bool) {n : ℕ} {M : RowMate n} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) {v : ℕ} (hv : v < 2 * n) (hV : σ.ptrs PV = v) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h0 : okR 0)
    (hm : ∀ i : Fin n, okR (mateVal (M i) + 1)) :
    ∃ σ', Runs okR okP (initBody fin) σ σ' (600 * n + 40) ∧
      Fr [T1, T2, T3] [Q1, C1] [kD, kLEV] σ σ' ∧
      σ'.mem = update (update σ.mem (addr kD v) (initOf fin M (vof v hv))) (addr kLEV v) 0 := by
  obtain ⟨hZ, hone, hn, h2n⟩ := hctx
  have hctx : Ctx n σ := ⟨hZ, hone, hn, h2n⟩
  have r0 := Runs.const (okR := okR) (okP := okP) (d := T3) (c := 0) (σ := σ) h0
  set σ0 : St := ⟨update σ.regs T3 0, σ.ptrs, σ.mem⟩
  have f0 : Fr [T3] [] [] σ σ0 := Fr.setReg σ T3 0
  have hctx0 := hctx.of_fr f0 (by decide) (by decide)
  have hV0 : σ0.ptrs PV = v := hV
  -- the middle store
  have key : ∃ σ1, Runs okR okP (ifple PN PV (storeArr kD PV T3)
      (if fin then storeArr kD PV ONE else
        seqs [loadArr T1 kMATE PV, op (.add T2 T1 ONE),
          ifle T2 (storeArr kD PV ONE) (storeArr kD PV T3)])) σ0 σ1 (300 * n + 20) ∧
      Fr [T1, T2] [Q1, C1] [kD] σ0 σ1 ∧ σ1.regs T3 = 0 ∧
      σ1.mem = update σ.mem (addr kD v) (initOf fin M (vof v hv)) := by
    by_cases hvn : n ≤ v
    · have c : σ0.ptrs PN ≤ σ0.ptrs PV := by
        show σ.ptrs PN ≤ σ.ptrs PV; rw [hn, hV]; exact_mod_cast hvn
      obtain ⟨σ1, r1, f1, e1⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kD) (e := PV) (r := T3)
        (by decide) hV0 hctx0.1 hP (by nlinarith)
      refine ⟨σ1, (Runs.ifpleT c r1).mono (by nlinarith), f1.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
        by rw [f1.regs _ (by decide)]; simp [σ0], ?_⟩
      rw [e1, vof_ge v hv hvn]
      cases fin <;> simp [σ0, initOf, finalInit, phaseInit]
    · have c : ¬ σ0.ptrs PN ≤ σ0.ptrs PV := by
        show ¬ σ.ptrs PN ≤ σ.ptrs PV; rw [hn, hV]; exact_mod_cast hvn
      have hvv : vof v hv = .inl ⟨v, by omega⟩ := vof_lt v hv (by omega)
      cases fin with
      | true =>
        obtain ⟨σ1, r1, f1, e1⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kD) (e := PV)
          (r := ONE) (by decide) hV0 hctx0.1 hP (by nlinarith)
        refine ⟨σ1, (Runs.ifpleF c r1).mono (by nlinarith), f1.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
          by rw [f1.regs _ (by decide)]; simp [σ0], ?_⟩
        rw [e1, hvv]; simp [σ0, update_of_ne (show ONE ≠ T3 by decide), hone, initOf, finalInit]
      | false =>
        obtain ⟨σ1, r1, f1, e1⟩ := loadArr_spec (okR := okR) (okP := okP) (d := T1) (k := kMATE)
          (e := PV) (by decide) hV0 hctx0.1 hP (by nlinarith)
        have hT1 : σ1.regs T1 = mateVal (M ⟨v, by omega⟩) := by rw [e1]; exact hM ⟨v, by omega⟩
        have hone1 : σ1.regs ONE = 1 := by
          rw [f1.regs _ (by decide)]; show update σ.regs T3 0 ONE = 1
          rw [update_of_ne (by decide)]; exact hone
        have r2 := Runs.add (okR := okR) (okP := okP) (d := T2) (i := T1) (j := ONE) (σ := σ1) (by
          rw [hT1, hone1]; exact hm _)
        set σ2 : St := ⟨update σ1.regs T2 (σ1.regs T1 + σ1.regs ONE), σ1.ptrs, σ1.mem⟩
        have f2 := f1.trans (Fr.setReg σ1 T2 (σ1.regs T1 + σ1.regs ONE))
        have hctx2 := hctx0.of_fr f2 (by decide) (by decide)
        have hV2 : σ2.ptrs PV = v := by rw [f2.ptrs _ (by decide)]; exact hV0
        have hmem2 : σ2.mem = σ.mem := by funext a; exact (f0.trans f2).mem a (by simp)
        have hT2 : σ2.regs T2 = mateVal (M ⟨v, by omega⟩) + 1 := by simp [σ2, hT1, hone1]
        by_cases hfree : M ⟨v, by omega⟩ = none
        · have c2 : σ2.regs T2 ≤ 0 := by rw [hT2]; exact (mateVal_none_iff _).2 hfree
          obtain ⟨σ3, r3, f3, e3⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kD) (e := PV)
            (r := ONE) (by decide) hV2 hctx2.1 hP (by nlinarith)
          refine ⟨σ3, (Runs.ifpleF c (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
            (Runs.ifleT (r := T2) (b := storeArr kD PV T3) c2 r3) Runs.seqs_nil)))).mono (by nlinarith),
            (f2.trans f3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_, ?_⟩
          · rw [f3.regs _ (by decide), f2.regs _ (by decide)]; simp [σ0]
          · rw [e3, hmem2, hvv, hctx2.2.1]; simp [initOf, phaseInit, hfree]
        · have c2 : ¬ σ2.regs T2 ≤ 0 := by rw [hT2]; exact fun h => hfree ((mateVal_none_iff _).1 h)
          obtain ⟨σ3, r3, f3, e3⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kD) (e := PV)
            (r := T3) (by decide) hV2 hctx2.1 hP (by nlinarith)
          have hT3 : σ2.regs T3 = 0 := by rw [f2.regs _ (by decide)]; simp [σ0]
          refine ⟨σ3, (Runs.ifpleF c (Runs.seqs_cons r1 (Runs.seqs_cons r2 (Runs.seqs_cons
            (Runs.ifleF (r := T2) (a := storeArr kD PV ONE) c2 r3) Runs.seqs_nil)))).mono (by nlinarith),
            (f2.trans f3).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), by rw [f3.regs _ (by decide), hT3], ?_⟩
          rw [e3, hmem2, hvv, hT3]; simp [initOf, phaseInit, hfree]
  obtain ⟨σ1, r1, f1, hT3, e1⟩ := key
  have hctx1 := hctx0.of_fr f1 (by decide) (by decide)
  obtain ⟨σ2, r2, f2, e2⟩ := storeArr_spec (okR := okR) (okP := okP) (k := kLEV) (e := PV) (r := T3)
    (by decide) (σ := σ1) (by rw [f1.ptrs _ (by decide)]; exact hV0) hctx1.1 hP (by nlinarith)
  refine ⟨σ2, (Runs.seqs_cons r0 (Runs.seqs_cons r1 (Runs.seqs_cons r2 Runs.seqs_nil))).mono
    (by nlinarith), ((f0.trans f1).trans f2).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), ?_⟩
  rw [e2, e1, hT3]


def initLoop (fin : Bool) : Stmt := seq (op (.pset PV 0)) (forUp PV P2N (initBody fin))

theorem initLoop_spec (fin : Bool) {n : ℕ} {M : RowMate n} {σ : St} (hctx : Ctx n σ)
    (hM : RepMate kMATE M σ) {PB : ℕ}
    (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h0 : okR 0)
    (hm : ∀ i : Fin n, okR (mateVal (M i) + 1)) :
    ∃ σ', Runs okR okP (initLoop fin) σ σ' (2 * n * (600 * n + 43) + 2) ∧
      Fr [T1, T2, T3] [Q1, C1, PV] [kD, kLEV] σ σ' ∧
      RepV kD (initOf fin M) σ' ∧ RepV kLEV (fun _ : Vertex n => (0:ℝ)) σ' := by
  have h0' := Runs.pset0 (okR := okR) (okP := okP) (i := PV) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs PV 0, σ.mem⟩
  have f0 : Fr [] [PV] [] σ σ0 := Fr.setPtr σ PV 0
  let J : ℕ → St → Prop := fun j x => Ctx n x ∧ Fr [T1, T2, T3] [Q1, C1, PV] [kD, kLEV] σ x ∧
    (∀ w : Vertex n, arr x kD (vidx w) = if vidx w < j then initOf fin M w else arr σ kD (vidx w)) ∧
    (∀ w : Vertex n, arr x kLEV (vidx w) = if vidx w < j then 0 else arr σ kLEV (vidx w))
  have hJ0 : J 0 σ0 := ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    fun w => by simp [σ0, arr], fun w => by simp [σ0, arr]⟩
  obtain ⟨y, hy, ⟨-, fy, eD, eL⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := PV)
    (hi := P2N) (body := initBody fin) 0 (2 * n) (600 * n + 40) J
    (by
      intro j hj x ⟨hc, hf, hd, hl⟩ hxi hxh
      have hMx : RepMate kMATE M x := hM.of_fr hf (by decide) (by decide)
      obtain ⟨x1, r1, f1, e1⟩ := initBody_spec (okR := okR) (okP := okP) fin hc hMx hj
        (by simpa using hxi) hP hPB h0 hm
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr (Fr.setPtr x1 PV _) (by decide) (by decide),
        ((hf.trans f1).trans (Fr.setPtr x1 PV _)).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
        fun w => ?_, fun w => ?_⟩
      · show x1.mem (addr kD (vidx w)) = _
        rw [e1, arr_upd _ _ _ _ _ _ (by decide) (by decide), arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hw : vidx w = j
        · subst hw; simp [vof_vidx]
        · rw [if_neg (by simp), if_neg (by simp [hw])]
          have := hd w; simp only [arr] at this; rw [this]
          by_cases h : vidx w < j
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]; rfl
      · show x1.mem (addr kLEV (vidx w)) = _
        rw [e1, arr_upd _ _ _ _ _ _ (by decide) (by decide)]
        by_cases hw : vidx w = j
        · subst hw; simp
        · rw [if_neg (by simp [hw]), arr_upd _ _ _ _ _ _ (by decide) (by decide), if_neg (by simp)]
          have := hl w; simp only [arr] at this; rw [this]
          by_cases h : vidx w < j
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]; rfl)
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ PV by decide), hctx.2.2.2])
  refine ⟨y, (Runs.seq h0' hy).mono (by nlinarith), fy, fun w => ?_, fun w => ?_⟩
  · rw [eD w, if_pos (vidx_lt w)]
  · rw [eL w, if_pos (vidx_lt w)]


/-! ### `2n` rounds -/

def runLoop (fin : Bool) : Stmt := seq (op (.pset LK 0)) (forUp LK P2N (bfRoundCode fin))

/-- The Bellman–Ford state of the implementation. -/
noncomputable def bfSt (fin : Bool) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (k : ℕ) :
    (Vertex n → ℝ) × (Vertex n → ℕ) :=
  bfRun (vlist n) (arcOf fin A M) (initOf fin M) k

theorem runLoop_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ)
    (hD : RepV kD (initOf fin M) σ) (hL : RepV kLEV (fun _ : Vertex n => (0:ℝ)) σ)
    {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB)
    (hok : ∀ k < 2 * n, BFOK okR A M fin k (bfSt fin A M k)) :
    ∃ σ', Runs okR okP (runLoop fin) σ σ' (2 * n * (roundCost n + 3) + 2) ∧
      Fr rsRound (psRound ++ [LK]) [kD, kND, kLEV] σ σ' ∧
      RepV kD (bfSt fin A M (2 * n)).1 σ' ∧
      RepV kLEV (fun x => ((bfSt fin A M (2 * n)).2 x : ℝ)) σ' := by
  have h0' := Runs.pset0 (okR := okR) (okP := okP) (i := LK) (σ := σ) (okP_of hP (by omega) (by omega))
  set σ0 : St := ⟨σ.regs, update σ.ptrs LK 0, σ.mem⟩
  have f0 : Fr [] [LK] [] σ σ0 := Fr.setPtr σ LK 0
  let J : ℕ → St → Prop := fun k x => Ctx n x ∧ Fr rsRound (psRound ++ [LK]) [kD, kND, kLEV] σ x ∧
    RepV kD (bfSt fin A M k).1 x ∧ RepV kLEV (fun w => ((bfSt fin A M k).2 w : ℝ)) x
  have hJ0 : J 0 σ0 := ⟨hctx.of_fr f0 (by decide) (by decide), f0.mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
    hD.of_fr f0 (by decide) (by simp), by
      have := hL.of_fr f0 (by decide) (by simp); intro w; rw [this w]; simp [bfSt, bfRun]⟩
  obtain ⟨y, hy, ⟨-, fy, eD, eL⟩, -, -⟩ := Runs.forUp_inv (okR := okR) (okP := okP) (i := LK)
    (hi := P2N) (body := bfRoundCode fin) 0 (2 * n) (roundCost n) J
    (by
      intro j hj x ⟨hc, hf, hd, hl⟩ hxi hxh
      obtain ⟨x1, r1, f1, e1, e2⟩ := bfRoundCode_spec (okR := okR) (okP := okP) fin hc
        (hA.of_fr hf) (hM.of_fr hf (by decide) (by decide)) hd hl (k := j) (by simpa using hxi)
        (by omega) hP hPB (hok j hj)
      refine ⟨x1, r1, by rw [f1.ptrs _ (by decide)]; exact hxi,
        by rw [f1.ptrs _ (by decide)]; exact hxh, okP_of hP (by omega) (by push_cast; nlinarith), ?_⟩
      have fS := Fr.setPtr x1 LK ((0:ℤ) + j + 1)
      refine ⟨(hc.of_fr f1 (by decide) (by decide)).of_fr fS (by decide) (by decide),
        ((hf.trans f1).trans fS).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))),
        e1.of_fr fS (by decide) (by simp), e2.of_fr fS (by decide) (by simp)⟩)
    σ0 hJ0 (by simp [σ0]) (by simp [σ0, update_of_ne (show P2N ≠ LK by decide), hctx.2.2.2])
  exact ⟨y, (Runs.seq h0' hy).mono (by nlinarith), fy, eD, eL⟩

def bfCode (fin : Bool) : Stmt := seq (initLoop fin) (runLoop fin)

def bfCost (n : ℕ) : ℕ := 2 * n * (600 * n + 43) + 2 + (2 * n * (roundCost n + 3) + 2)

theorem bfCode_spec (fin : Bool) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : RowMate n}
    {σ : St} (hctx : Ctx n σ) (hA : Inp A σ) (hM : RepMate kMATE M σ)
    {PB : ℕ} (hP : PtrOK okP PB) (hPB : 64 * (n + 2) ^ 2 ≤ PB) (h0 : okR 0)
    (hm : ∀ i : Fin n, okR (mateVal (M i) + 1))
    (hok : ∀ k < 2 * n, BFOK okR A M fin k (bfSt fin A M k)) :
    ∃ σ', Runs okR okP (bfCode fin) σ σ' (bfCost n) ∧
      Fr rsRound (psRound ++ [LK]) [kD, kND, kLEV] σ σ' ∧
      RepV kD (bfSt fin A M (2 * n)).1 σ' ∧
      RepV kLEV (fun x => ((bfSt fin A M (2 * n)).2 x : ℝ)) σ' := by
  obtain ⟨σ1, r1, f1, d1, l1⟩ := initLoop_spec (okR := okR) (okP := okP) fin hctx hM hP hPB h0 hm
  obtain ⟨σ2, r2, f2, d2, l2⟩ := runLoop_spec (okR := okR) (okP := okP) fin
    (hctx.of_fr f1 (by decide) (by decide)) (hA.of_fr f1) (hM.of_fr f1 (by decide) (by decide))
    d1 l1 hP hPB hok
  exact ⟨σ2, Runs.seq r1 r2, (f1.trans f2).mono (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))) (by (first | decide | simp | (intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;> omega))), d2, l2⟩

end SC
end DetPermanentApprox.RAM

end


