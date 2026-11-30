-- Prove2me | Definitions.hex_49.hex_09.Def_DetPermanentApprox_P_14_topA
-- name    : DetPermanentApprox_P_14_topA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:29:22.740027+00:00
-- url     : https://prove2.me/theorems/49096386-0154-57c5-a4dc-4d835f3bbc51
-- title:
--   Top-level real-RAM program, part 1: composition and execution
-- statement:
--   The top-level program for Theorem 1.1 on the real RAM: reading the input $n, A$, the cases $n\le1$, phase A with copying of the rounded matrix, setup of phase B, the final division by $S=\prod X\prod Y$ into the output cell, its execution specification (output $=$ `algOut s A`), and the proof that the program only uses rational constants.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_90.hex_26.Def_DetPermanentApprox_RAM_Lemmas
import Definitions.hex_3a.hex_1f.Def_DetPermanentApprox_Alg_Main
import Theorems.hex_55.hex_40.Thm_DetPermanentApprox_Alg_phaseA_correct
import Definitions.hex_6f.hex_86.Def_DetPermanentApprox_P_05_ramoptB
import Definitions.hex_b7.hex_34.Def_DetPermanentApprox_P_11_bglue
import Definitions.hex_fd.hex_9f.Def_DetPermanentApprox_P_03b_ramscaleC
import Definitions.hex_75.hex_fe.Def_DetPermanentApprox_P_01_scalemath
import Definitions.hex_a9.hex_5f.Def_DetPermanentApprox_P_12_btrace

-- ===== Sol_RAMTOP_base =====
section

/-! RAMTOP base: syntactic register frames and rational-constant programs. -/

namespace DetPermanentApprox.RAM

open SmaleNinth

/-- Destination register of a straight-line instruction (if it writes a real register). -/
def instrDst : RAMInstr → Option ℕ
  | .const d _ => some d
  | .add d _ _ => some d
  | .sub d _ _ => some d
  | .mul d _ _ => some d
  | .div d _ _ => some d
  | .load d _ => some d
  | _ => none

/-- `regFree r s`: no instruction of `s` writes real register `r`. -/
def regFree (r : ℕ) : Stmt → Bool
  | .skip => true
  | .op i => instrDst i != some r
  | .seq a b => regFree r a && regFree r b
  | .ifle _ a b => regFree r a && regFree r b
  | .ifple _ _ a b => regFree r a && regFree r b
  | .whileGt _ b => regFree r b
  | .whilePgt _ _ b => regFree r b

theorem opEff_regs_of_dst {i : RAMInstr} {r : ℕ} (h : (instrDst i != some r) = true) (σ : St) :
    (opEff i σ).regs r = σ.regs r := by
  cases i <;> simp_all [instrDst, opEff, Function.update]
  all_goals (intro h'; subst h'; simp_all)

theorem Exec.regs_frame {G : St → Prop} {s : Stmt} {σ σ' : St} {t : ℕ} (h : Exec G s σ σ' t)
    {r : ℕ} (hf : regFree r s = true) : σ'.regs r = σ.regs r := by
  induction h with
  | skip _ => rfl
  | op _ _ _ _ => exact opEff_regs_of_dst hf _
  | seq _ _ ih1 ih2 =>
      simp only [regFree, Bool.and_eq_true] at hf; rw [ih2 hf.2, ih1 hf.1]
  | ifleT _ _ ih => simp only [regFree, Bool.and_eq_true] at hf; exact ih hf.1
  | ifleF _ _ ih => simp only [regFree, Bool.and_eq_true] at hf; exact ih hf.2
  | ifpleT _ _ ih => simp only [regFree, Bool.and_eq_true] at hf; exact ih hf.1
  | ifpleF _ _ ih => simp only [regFree, Bool.and_eq_true] at hf; exact ih hf.2
  | whileGtExit _ _ => rfl
  | whileGtStep _ _ _ ih1 ih2 => rw [ih2 hf, ih1 hf]
  | whilePgtExit _ _ => rfl
  | whilePgtStep _ _ _ ih1 ih2 => rw [ih2 hf, ih1 hf]

/-! ### Rational constants -/

/-- The constant carried by an instruction is rational (vacuous for non-`const`). -/
def RatInstr : RAMInstr → Prop
  | .const _ c => ∃ q : ℚ, c = (q : ℝ)
  | _ => True

/-- Every `const` in a statement carries a rational constant. -/
def RatStmt : Stmt → Prop
  | .skip => True
  | .op i => RatInstr i
  | .seq a b => RatStmt a ∧ RatStmt b
  | .ifle _ a b => RatStmt a ∧ RatStmt b
  | .ifple _ _ a b => RatStmt a ∧ RatStmt b
  | .whileGt _ b => RatStmt b
  | .whilePgt _ _ b => RatStmt b

theorem RatStmt.compile {s : Stmt} (h : RatStmt s) (off : ℕ) : ∀ i ∈ s.compile off, RatInstr i := by
  induction s generalizing off with
  | skip => simp [Stmt.compile]
  | op i => intro j hj; simp only [Stmt.compile, List.mem_singleton] at hj; subst hj; exact h
  | seq a b iha ihb =>
      intro i hi; simp only [Stmt.compile, List.mem_append] at hi
      rcases hi with hi | hi
      · exact iha h.1 _ i hi
      · exact ihb h.2 _ i hi
  | ifle r a b iha ihb =>
      intro i hi; simp only [Stmt.compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · subst hi; trivial
      · exact ihb h.2 _ i hi
      · subst hi; trivial
      · exact iha h.1 _ i hi
  | ifple q q' a b iha ihb =>
      intro i hi; simp only [Stmt.compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | hi) | hi
      · subst hi; trivial
      · exact ihb h.2 _ i hi
      · subst hi; trivial
      · exact iha h.1 _ i hi
  | whileGt r b ih =>
      intro i hi; simp only [Stmt.compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | hi) | hi
      · subst hi; trivial
      · exact ih h _ i hi
      · subst hi; trivial
  | whilePgt q q' b ih =>
      intro i hi; simp only [Stmt.compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | hi) | hi
      · subst hi; trivial
      · exact ih h _ i hi
      · subst hi; trivial

theorem rationalProgram_mainProgram {s : Stmt} (h : RatStmt s) :
    Main.RationalProgram (mainProgram s) := by
  intro i hi
  simp only [mainProgram, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | hi
  · have := RatStmt.compile h 0 i hi
    cases i <;> simp_all [RatInstr]
  · subst hi; trivial

theorem RatStmt.seqs {l : List Stmt} (h : ∀ s ∈ l, RatStmt s) : RatStmt (Stmt.seqs l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a (by simp), ih fun s hs => h s (by simp [hs])⟩

theorem regFree_seqs {r : ℕ} {l : List Stmt} (h : ∀ s ∈ l, regFree r s = true) :
    regFree r (Stmt.seqs l) = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [Stmt.seqs, regFree, Bool.and_eq_true]
      exact ⟨h a (by simp), ih fun s hs => h s (by simp [hs])⟩

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_setup =====
section

/-! RAMTOP: set-up between phase A and phase B. Inputs: `regs 103 = n`, `regs 102 = p`.
Outputs: the parameter registers of `paramProg`, pointers `200 = n`, `201 = 2n`. -/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable def setupB (s : ℕ) : Stmt :=
  seqs [copyReg 200 103, copyReg 201 102, paramProg s, realToPtr 200 200 104 105,
    op (.add 106 200 200), realToPtr 106 201 104 105]

noncomputable def setupCost (n p s : ℕ) : ℕ := 2 + 2 + paramCost n p s + (4 * n + 5) + 1 + (4 * (2 * n) + 5)

/-- Output condition of the set-up. -/
def SetupPost (n p s : ℕ) (σ0 σ : St) : Prop :=
  σ.mem = σ0.mem ∧ (∀ r, r < 200 → r ≠ 104 → r ≠ 105 → r ≠ 106 → σ.regs r = σ0.regs r) ∧
  σ.ptrs 200 = n ∧ σ.ptrs 201 = 2 * n ∧
  σ.regs 208 = (Alg.rounds n p s : ℝ) ∧
  σ.regs 209 = 2 ^ Alg.gradPrec n p s ∧ σ.regs 210 = 1 / 2 ^ Alg.stepExp n p s ∧
  σ.regs 211 = 2 ^ (2 * Alg.boxInt n p s) ∧ σ.regs 212 = 1 / 2 ^ (2 * Alg.boxInt n p s)

theorem setupB_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (n p s : ℕ) (σ0 : St)
    (hσ0 : RegBound okR okP σ0) (h103 : σ0.regs 103 = n) (h102 : σ0.regs 102 = p)
    (hR0 : okR 0) (hR1 : okR 1) (hRn : ∀ k : ℕ, k ≤ 2 * n → okR k)
    (hPn : ∀ k : ℕ, k ≤ 2 * n → okP k) (hRp : ∀ v ∈ ParamVals n p s, okR v) :
    ∃ σ t, Exec (RegBound okR okP) (setupB s) σ0 σ t ∧ RegBound okR okP σ ∧
      SetupPost n p s σ0 σ ∧ t ≤ setupCost n p s := by
  -- copyReg 200 103
  have e1 := copyReg_spec (okP := okP) (d := 200) (s := 103) (by norm_num) hσ0 hR0
  set σ1 : St := ⟨update σ0.regs 200 (σ0.regs 103), σ0.ptrs, σ0.mem⟩ with hσ1
  have hb1 : RegBound okR okP σ1 := hσ0.setReg (hσ0.1 103)
  have e2 := copyReg_spec (okP := okP) (d := 201) (s := 102) (by norm_num) hb1 hR0
  set σ2 : St := ⟨update σ1.regs 201 (σ1.regs 102), σ1.ptrs, σ1.mem⟩ with hσ2
  have hb2 : RegBound okR okP σ2 := hb1.setReg (hb1.1 102)
  have h2n : σ2.regs 200 = n := by simp [σ2, σ1, update, h103]
  have h2p : σ2.regs 201 = p := by simp [σ2, σ1, update, h102]
  obtain ⟨σ3, t3, e3, ⟨hb3, hfr3, hpp⟩, ht3⟩ := paramProg_spec (okP := okP) n p s hRp σ2 hb2 h2n h2p σ2 rfl
  obtain ⟨hp200, hp201, -, -, -, -, hp208, hp209, hp210, hp211, hp212⟩ := hpp
  obtain ⟨t4, e4, ht4⟩ := realToPtr_spec (okR := okR) (okP := okP) (r := 200) (q := 200) (tmp := 104)
    (one := 105) (by norm_num) (by norm_num) (by norm_num) n hp200 hb3
    (fun k hk => hRn k (by omega)) hR1 (fun k hk => hPn k (by omega))
  set σ4 : St := ⟨update (update σ3.regs 105 1) 104 0, update σ3.ptrs 200 n, σ3.mem⟩ with hσ4
  have hb4 : RegBound okR okP σ4 := e4.finish
  have h4n : σ4.regs 200 = n := by simp [σ4, update, hp200]
  have hb5 : RegBound okR okP (opEff (.add 106 200 200) σ4) := by
    simp only [opEff_add]; refine hb4.setReg ?_
    rw [h4n]; have := hRn (n + n) (by omega); push_cast at this; exact this
  have e5 : Exec (RegBound okR okP) (op (.add 106 200 200)) σ4 (opEff (.add 106 200 200) σ4) 1 :=
    exec_op' (isStraight_add _ _ _) (by intros; simp) hb4 hb5
  set σ5 := opEff (.add 106 200 200) σ4 with hσ5
  have h5 : σ5.regs 106 = ((2 * n : ℕ) : ℝ) := by simp [σ5, update, h4n]; push_cast; ring
  obtain ⟨t6, e6, ht6⟩ := realToPtr_spec (okR := okR) (okP := okP) (r := 106) (q := 201) (tmp := 104)
    (one := 105) (by norm_num) (by norm_num) (by norm_num) (2 * n) h5 hb5
    (fun k hk => hRn k hk) hR1 (fun k hk => hPn k hk)
  set σ6 : St := ⟨update (update σ5.regs 105 1) 104 0, update σ5.ptrs 201 (2 * n : ℕ), σ5.mem⟩
  have e : Exec (RegBound okR okP) (setupB s) σ0 σ6 (2 + (2 + (t3 + (t4 + (1 + (t6 + 0)))))) :=
    Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_cons e4
      (Exec.seqs_cons e5 (Exec.seqs_cons e6 (Exec.seqs_nil e6.finish))))))
  refine ⟨σ6, _, e, e6.finish, ?_, by unfold setupCost; omega⟩
  have hm3 : σ3.mem = σ2.mem := hfr3.2.1
  have hq3 : σ3.ptrs = σ2.ptrs := hfr3.1
  have hr3 : ∀ r, r < 200 → σ3.regs r = σ2.regs r := fun r hr => hfr3.reg (by
    simp only [OptBlock]; omega)
  refine ⟨?_, fun r hr h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σ6, σ5, σ4, hm3, σ2, σ1]
  · simp [σ6, σ5, σ4, update, h1, h2, h3, hr3 r hr, σ2, σ1, show r ≠ 200 by omega,
      show r ≠ 201 by omega]
  · simp [σ6, σ5, σ4, update]
  · simp [σ6, σ5, σ4, update]
  · simp [σ6, σ5, σ4, update, hp208]
  · simp [σ6, σ5, σ4, update, hp209]
  · simp [σ6, σ5, σ4, update, hp210]
  · simp [σ6, σ5, σ4, update, hp211]
  · simp [σ6, σ5, σ4, update, hp212]

theorem regFree_setupB (s : ℕ) : regFree 100 (setupB s) = true ∧ regFree 101 (setupB s) = true :=
  ⟨rfl, rfl⟩

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_input =====
section

/-! RAMTOP: the initial state of a matrix input. -/

namespace DetPermanentApprox.RAM

open Main

theorem flatten_getD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => A i j).flatten.getD (i * n + j) 0 =
      A i j := by
  rw [List.getD_eq_getElem?_getD]
  have key : ∀ (L : List (List ℝ)) (hL : ∀ l ∈ L, l.length = n) (i : ℕ) (hi : i < L.length)
      (j : ℕ) (hj : j < n), L.flatten[i * n + j]? = L[i][j]? := by
    intro L hL
    induction L with
    | nil => intro i hi; simp at hi
    | cons l L ih =>
      intro i hi j hj
      have hl : l.length = n := hL l (by simp)
      cases i with
      | zero => simp [List.flatten_cons, List.getElem?_append_left (by omega : j < l.length)]
      | succ i =>
        rw [List.flatten_cons, List.getElem?_append_right (by rw [hl]; nlinarith)]
        rw [hl, show (i + 1) * n + j - n = i * n + j by rw [Nat.succ_mul]; omega]
        rw [ih (fun l' hl' => hL l' (by simp [hl'])) i (by simpa using hi) j hj]
        simp
  rw [key _ (by simp) i (by simp) j j.2]
  simp

theorem matrixInput_getD_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (matrixInput A).getD 0 0 = n := by simp [matrixInput]

theorem matrixInput_getD_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (matrixInput A).getD (1 + (i * n + j)) 0 = A i j := by
  rw [add_comm]; simp only [matrixInput, List.getD_cons_succ]; exact flatten_getD A i j

theorem initSt_mem_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (initSt (matrixInput A)).mem 0 = n := by
  simp [initSt, matrixInput]

theorem initSt_mem_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (initSt (matrixInput A)).mem (1 + (i : ℤ) * n + j) = A i j := by
  simp only [initSt]
  rw [if_pos (by positivity)]
  have : (1 + (i : ℤ) * n + j).toNat = 1 + ((i : ℕ) * n + j) := by omega
  rw [this, matrixInput_getD_entry]

theorem mem_matrixInput {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {v : ℝ} (hv : v ∈ matrixInput A) :
    v = n ∨ ∃ i j, v = A i j := by
  simp only [matrixInput, List.mem_cons, List.mem_flatten] at hv
  rcases hv with h | ⟨l, hl, hvl⟩
  · exact Or.inl h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hvl
    exact Or.inr ⟨i, j, hj.symm⟩

theorem initSt_regBound {okR : ℝ → Prop} {okP : ℤ → Prop} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h0 : okR 0) (hn : okR n) (hA : ∀ i j, okR (A i j)) (hp : okP 0) :
    RegBound okR okP (initSt (matrixInput A)) := by
  refine ⟨fun _ => h0, fun a => ?_, fun _ => hp⟩
  simp only [initSt]
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases hk : (matrixInput A)[a.toNat]? with
    | none => simpa using h0
    | some v =>
      simp only [Option.getD_some]
      rcases mem_matrixInput A (List.mem_of_getElem? hk) with h | ⟨i, j, h⟩
      · rw [h]; exact hn
      · rw [h]; exact hA i j
  · exact h0

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_top =====
section

/-! RAMTOP: the top-level program (phase A as a parameter) and its specification. -/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main

/-- Specification required of the phase-A program (including copying `C` into array 0):
from any state holding the input matrix in memory, it ends with `regs 103 = n`, a flag in
register 100 (`≤ 0` iff the assignment phase fails), `S = ∏X ∏Y` in register 101, `p` in
register 102 and the rounded matrix `C` row-major in array 0. -/
def PhaseASpec (okR : ℝ → Prop) (okP : ℤ → Prop) (phA : Stmt) (s : ℕ) (Ta : ℕ → ℕ)
    (OKA : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) → OKA A →
  ∀ σ0 : St, RegBound okR okP σ0 → σ0.mem 0 = n →
    (∀ i j : Fin n, σ0.mem (1 + (i : ℤ) * n + j) = A i j) →
  ∃ σ t, Exec (RegBound okR okP) phA σ0 σ t ∧ t ≤ Ta n ∧ RegBound okR okP σ ∧ σ.regs 103 = n ∧
    (Alg.scaling A = none → σ.regs 100 ≤ 0) ∧
    (∀ X Y, Alg.scaling A = some (X, Y) → ¬ σ.regs 100 ≤ 0 ∧
      σ.regs 101 = (∏ i, X i) * ∏ j, Y j ∧ σ.regs 102 = (Alg.precision n s : ℕ) ∧
      ∀ i j : Fin n, σ.mem (addr 0 (i * n + j)) =
        ((Alg.roundUp (Alg.scaleMatrix A X Y) (Alg.precision n s) i j : ℚ) : ℝ))

/-- Side conditions of `phaseB_spec`. -/
def PhaseBSide (okR : ℝ → Prop) (okP : ℤ → Prop) (s : ℕ) (evalSub expSub : Stmt) {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℚ) (p Teval Texp : ℕ) (GB : ℝ) : Prop :=
  ∃ (Xok : (Vertex n → ℚ) → Prop) (PB : ℕ), EvalSpec okR okP evalSub C s Xok Teval ∧
    ExpSpec okR okP expSub C s Xok Texp ∧ 64 * (n * n + 4 * n) + 70 ≤ PB ∧
    (∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z) ∧
    (∀ k < Alg.rounds n p s, Xok (trajectory C p s k).x) ∧
    (∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB) ∧
    (∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ)) ∧
    okR (Alg.optValue C p s : ℝ) ∧ okR ((3 * degreeCutoff s / 8 : ℚ) : ℝ) ∧
    okR ((targetMarginal s : ℚ) : ℝ)

/-- All value side conditions of the top-level program on input `A`. -/
def TopOK (okR : ℝ → Prop) (okP : ℤ → Prop) (s : ℕ) (evalSub expSub : Stmt)
    (Teval Texp : ℕ → ℕ) (GB : ℕ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  okR 0 ∧ okR 1 ∧ okP 0 ∧ okP 1 ∧ okP (-1) ∧ (∀ k : ℕ, k ≤ 2 * n → okR k ∧ okP k) ∧
    (∀ i j, okR (A i j)) ∧ okR ((n : ℝ) - 1) ∧ okR (Alg.algOut s A) ∧
    ∀ X Y, 2 ≤ n → Alg.scaling A = some (X, Y) →
      (∀ v ∈ ParamVals n (Alg.precision n s) s, okR v) ∧
      PhaseBSide okR okP s evalSub expSub (Alg.roundUp (Alg.scaleMatrix A X Y) (Alg.precision n s))
        (Alg.precision n s) (Teval n) (Texp n) (GB n)

/-- Store register 2 into the output cell. -/
def outOps : List RAMInstr := [.pset 1 (-1), .store 1 2]

/-- The top-level program. -/
noncomputable def topProg (s : ℕ) (phA evalSub expSub : Stmt) : Stmt :=
  seqs [ops [.pset 1 0, .load 1 1],
    ifle 1 (ops ([.const 2 1] ++ outOps))
      (seqs [ops [.const 2 1, .sub 3 1 2],
        ifle 3 (ops ([.pset 1 1, .load 2 1] ++ outOps))
          (seqs [phA, ifle 100 (ops ([.const 2 0] ++ outOps))
            (seqs [setupB s, phaseBProg s evalSub expSub, ops ([.div 2 223 101] ++ outOps)])])])]

/-- Running time of the top-level program for `n ≥ 2`. -/
noncomputable def topCost (s : ℕ) (Ta Teval Texp : ℕ → ℕ) (GB : ℕ → ℝ) (n : ℕ) : ℕ :=
  20 + Ta n + setupCost n (Alg.precision n s) s +
    phaseBCost n (Alg.precision n s) s (Teval n) (Texp n) (GB n)

theorem regFree_phaseBProg (s : ℕ) {evalSub expSub : Stmt} (hfE : regFree 101 evalSub = true)
    (hfX : regFree 101 expSub = true) : regFree 101 (phaseBProg s evalSub expSub) = true := by
  have h1 : regFree 101 (initProg s) = true := rfl
  have h2 : regFree 101 stageABC = true := rfl
  have h3 : regFree 101 stageE = true := rfl
  have h4 : regFree 101 (corrProg 0 1 2 5 4) = true := rfl
  have h5 : regFree 101 (tmPass 4) = true := rfl
  have h6 : regFree 101 (recProg 2) = true := rfl
  have h7 : regFree 101 finalProg = true := rfl
  simp [phaseBProg, loopProg, roundProg, noneProg, Stmt.seqs, regFree, ops, instrDst,
    h1, h2, h3, h4, h5, h6, h7, hfE, hfX]

theorem algOut_zero (s : ℕ) (A : Matrix (Fin 0) (Fin 0) ℝ) : Alg.algOut s A = 1 := by
  simp [Alg.algOut]

theorem algOut_one (s : ℕ) (A : Matrix (Fin 1) (Fin 1) ℝ) : Alg.algOut s A = A 0 0 := by
  simp [Alg.algOut]

theorem algOut_none (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Alg.scaling A = none) : Alg.algOut s A = 0 := by
  unfold Alg.algOut
  rw [if_neg (by omega), dif_neg (by omega), h]

theorem algOut_some (s : ℕ) {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) {X Y : Fin n → ℝ}
    (h : Alg.scaling A = some (X, Y)) : Alg.algOut s A =
      (Alg.optValue (Alg.roundUp (Alg.scaleMatrix A X Y) (Alg.precision n s)) (Alg.precision n s) s : ℝ) /
        ((∏ i, X i) * ∏ j, Y j) := by
  unfold Alg.algOut
  rw [if_neg (by omega), dif_neg (by omega), h]

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_phA =====
section

/-!
RAMTOP: the phase-A adapter. Runs RAMSCALE's `SC.phaseA s`, then copies the rounded matrix
from array 47 into array 0, and the flag, `S` and `p` into registers 100, 101, 102
(and `n` into register 103), establishing `PhaseASpec`.
-/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

/-- Copy code run after RAMSCALE's phase A. -/
def cpyC : Stmt :=
  seqs [ops [.pset 1 0, .load 103 1, .mul 104 103 103], realToPtr 104 310 105 106,
    ops [.pset 312 (addr 47 0), .pset 313 (addr 0 0)],
    mapLoop 311 310 [312, 313] 313 300 (op (.load 300 312)),
    copyReg 100 SC.OK, copyReg 101 SC.SR, copyReg 102 SC.PREG]

/-- The phase-A program used by the top level. -/
def phA (s : ℕ) : Stmt := seqs [SC.phaseA s, cpyC]

/-- Its cost. -/
def phACost (s n : ℕ) : ℕ :=
  SC.costA n (Alg.precision n s) + (3 + (4 * (n * n) + 5) + 2 + ((n * n) * 133 + 2) + 6)

/-- Value/pointer obligations of the adapter. -/
def PhAOK (okR : ℝ → Prop) (okP : ℤ → Prop) (s : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  SC.ValOK okR A s ∧ SC.PtrOK okP (64 * (n + 2) ^ 2) ∧ (∀ k : ℕ, k ≤ n * n → okR k)

theorem ceilExp_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (s : ℕ) :
    ∀ X Y, Alg.scaling A = some (X, Y) → ∀ i j,
      SC.ceilExp (A i j * X i * Y j * 2 ^ Alg.precision n s) ≤ Alg.precision n s := by
  intro X Y h i j
  obtain ⟨hX, hY, h1, -⟩ := (Alg.ScaleProof.scaling_correct hA).2 X Y h
  unfold SC.ceilExp
  apply Nat.clog_le_of_le_pow
  have h0 : 0 ≤ A i j * X i * Y j := by
    have := hA i j; have := hX i; have := hY j; positivity
  have : A i j * X i * Y j * 2 ^ Alg.precision n s ≤ ((2 ^ Alg.precision n s : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) < 2 ^ Alg.precision n s := by positivity
    nlinarith [h1 i j]
  exact Nat.ceil_le.2 this

theorem nn_le_PB (n : ℕ) : n * n ≤ 64 * (n + 2) ^ 2 := by nlinarith

theorem addr_off_bound (n k j : ℕ) (hk : k ≤ 47) (hj : j ≤ 64 * (n * n)) :
    |addr k 0 - (j : ℤ)| ≤ ((64 * (n + 2) ^ 2 : ℕ) : ℤ) := by
  unfold addr; rw [abs_le]; push_cast
  have : (j : ℤ) ≤ 64 * ((n : ℤ) * n) := by exact_mod_cast hj
  have : (k : ℤ) ≤ 47 := by exact_mod_cast hk
  constructor <;> nlinarith

theorem idx_lt (n : ℕ) (i j : Fin n) : (i : ℕ) * n + j < n * n := by
  have := i.2; have := j.2; nlinarith

theorem phA_spec {okR : ℝ → Prop} {okP : ℤ → Prop} (s : ℕ) :
    PhaseASpec okR okP (phA s) s (phACost s) (fun A => PhAOK okR okP s A) := by
  intro n hn A hA0 ⟨hval, hPtr, hRnat⟩ σ0 hb0 hm0 hin
  have hPB : 64 * (n + 2) ^ 2 ≤ 64 * (n + 2) ^ 2 := le_rfl
  obtain ⟨σA, rA, hmA, hnoneA, hsomeA⟩ := SC.phaseA_spec (okR := okR) (okP := okP) s hn A hm0
    (fun i j => by have := hin i j; push_cast at this ⊢; exact this) hPtr hPB hval
    (ceilExp_le A hA0 s)
  obtain ⟨tA, eA, htA⟩ := rA.exec hb0
  have hbA := eA.finish
  have hP : ∀ z : ℤ, |z| ≤ 64 * (n + 2) ^ 2 → okP z := fun z hz => hPtr z (by exact_mod_cast hz)
  have hnn : (n * n : ℕ) ≤ 64 * (n + 2) ^ 2 := nn_le_PB n
  have hR0 : okR 0 := by simpa using hRnat 0 (Nat.zero_le _)
  -- step 1: read n, square it
  have hok1 : OpsOK okR okP [.pset 1 0, .load 103 1, .mul 104 103 103] σA := by
    simp only [OpsOK_cons, OpsOK_nil, WOK, opEff_pset, opEff_load, St.mk_ptrs, St.mk_mem,
      update_self, update_of_ne (show (104 : ℕ) ≠ 103 by norm_num), and_true,
      true_and]
    refine ⟨hP 0 (by simp; positivity), ?_⟩
    rw [hmA 0 (by norm_num), hm0]
    exact_mod_cast hRnat (n * n) le_rfl
  have e1 := exec_ops hbA hok1
  set σ1 := runOps [.pset 1 0, .load 103 1, .mul 104 103 103] σA with hσ1
  have hb1 : RegBound okR okP σ1 := RegBound.run_ops _ hbA hok1
  have h1_103 : σ1.regs 103 = n := by
    simp [σ1, runOps, update, hmA 0 (by norm_num), hm0]
  have h1_104 : σ1.regs 104 = ((n * n : ℕ) : ℝ) := by
    simp [σ1, runOps, update, hmA 0 (by norm_num), hm0]
  have h1m : σ1.mem = σA.mem := by simp [σ1, runOps]
  -- step 2: pointer 310 := n²
  obtain ⟨t2, e2, ht2⟩ := realToPtr_spec (okR := okR) (okP := okP) (r := 104) (q := 310)
    (tmp := 105) (one := 106) (by norm_num) (by norm_num) (by norm_num) (n * n) h1_104 hb1
    (fun k hk => hRnat k hk) hval.one (fun k hk => hP k (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk.trans hnn))
  set σ2 : St := ⟨update (update σ1.regs 106 1) 105 0, update σ1.ptrs 310 (n * n : ℕ), σ1.mem⟩
  have hb2 : RegBound okR okP σ2 := e2.finish
  -- step 3: source/destination pointers
  have hok3 : OpsOK okR okP [.pset 312 (addr 47 0), .pset 313 (addr 0 0)] σ2 := by
    simp only [OpsOK_cons, OpsOK_nil, WOK, and_true]
    refine ⟨hPtr _ ?_, hPtr _ ?_⟩
    · simpa using addr_off_bound n 47 0 (by norm_num) (Nat.zero_le _)
    · simpa using addr_off_bound n 0 0 (by norm_num) (Nat.zero_le _)
  have e3 := exec_ops hb2 hok3
  set σ3 := runOps [.pset 312 (addr 47 0), .pset 313 (addr 0 0)] σ2 with hσ3
  have hb3 : RegBound okR okP σ3 := RegBound.run_ops _ hb2 hok3
  have h3m : σ3.mem = σA.mem := by simp [σ3, σ2, runOps, h1m]
  have h3_310 : σ3.ptrs 310 = (n * n : ℕ) := by simp [σ3, σ2, runOps, update]
  have h3_313 : σ3.ptrs 313 = addr 0 0 := by simp [σ3, runOps, update]
  have h3_312 : σ3.ptrs 312 = addr 47 0 := by simp [σ3, runOps, update]
  -- step 4: the copy loop
  have tL := mapLoop_spec (okR := okR) (okP := okP) (cnt := 311) (hi := 310) (pout := 313)
    (rv := 300) (ps := [312, 313]) (body := op (.load 300 312)) (WB := (· = 300)) (kout := 0)
    (o := 0) (N := n * n) (cb := 1) (f := fun z => σA.mem (addr 47 z)) σ3 (by simp) (by simp)
    (by simp) (by simp) (by norm_num) rfl hb3 h3_310 h3_313
    (fun j hj => hP j (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hj.trans hnn))
    (by
      intro q hq j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      apply hPtr
      rcases hq with rfl | rfl
      · rw [h3_312]; exact addr_off_bound n 47 j (by norm_num) hj
      · rw [h3_313]; exact addr_off_bound n 0 j (by norm_num) hj)
    (by
      intro z hz σ1' hI
      obtain ⟨hb', -, -, hps, -, hmem⟩ := hI
      refine Triple.op fun σ hσ => ?_
      subst hσ
      refine ⟨hb', trivial, hb'.op_eff trivial, Fr.setReg (Fr.refl _ _) rfl, ?_⟩
      simp only [opEff_load, St.mk_regs, update_self, St.mk_mem, St.mk_ptrs]
      rw [hps 312 (by simp), hmem, h3_312, addr_add, zero_add, updMany_other_array
        (by norm_num) (by norm_num) (by norm_num), h3m])
  obtain ⟨σ4, t4, e4, hI4, ht4⟩ := tL σ3 rfl
  obtain ⟨hb4, hr4, -, -, -, hm4⟩ := hI4
  -- step 5: register copies
  have e5 := copyReg_spec (okR := okR) (okP := okP) (d := 100) (s := SC.OK) (by decide) hb4 hR0
  set σ5 : St := ⟨update σ4.regs 100 (σ4.regs SC.OK), σ4.ptrs, σ4.mem⟩
  have e6 := copyReg_spec (okR := okR) (okP := okP) (d := 101) (s := SC.SR) (by decide) e5.finish hR0
  set σ6 : St := ⟨update σ5.regs 101 (σ5.regs SC.SR), σ5.ptrs, σ5.mem⟩
  have e7 := copyReg_spec (okR := okR) (okP := okP) (d := 102) (s := SC.PREG) (by decide) e6.finish
    hR0
  set σ7 : St := ⟨update σ6.regs 102 (σ6.regs SC.PREG), σ6.ptrs, σ6.mem⟩
  have eC := Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_cons e4
    (Exec.seqs_cons e5 (Exec.seqs_cons e6 (Exec.seqs_cons e7 (Exec.seqs_nil e7.finish)))))))
  have eT := Exec.seqs_cons eA (Exec.seqs_cons eC (Exec.seqs_nil eC.finish))
  -- register facts: regs of σ4 outside 300 are those of σ3
  have hr4' : ∀ r, r ≠ 300 → σ4.regs r = σ3.regs r := fun r hr => hr4 r hr
  have hreg3 : ∀ r, r ≠ 103 → r ≠ 104 → r ≠ 105 → r ≠ 106 → σ3.regs r = σA.regs r := by
    intro r h3 h4 h5 h6
    simp [σ3, σ2, σ1, runOps, update, h3, h4, h5, h6]
  have hOK : σ7.regs 100 = σA.regs SC.OK := by
    simp only [σ7, σ6, σ5, update]; simp
    rw [hr4' _ (by decide), hreg3 _ (by decide) (by decide) (by decide) (by decide)]
  have hSR : σ7.regs 101 = σA.regs SC.SR := by
    simp only [σ7, σ6, σ5, update]; simp
    rw [hr4' _ (by decide), hreg3 _ (by decide) (by decide) (by decide) (by decide)]
  have hPR : σ7.regs 102 = σA.regs SC.PREG := by
    simp only [σ7, σ6, σ5, update]; simp
    rw [hr4' _ (by decide), hreg3 _ (by decide) (by decide) (by decide) (by decide)]
  have h103 : σ7.regs 103 = n := by
    simp only [σ7, σ6, σ5, update]; simp
    rw [hr4' _ (by decide)]
    simp [σ3, σ2, update, h1_103]
  refine ⟨σ7, _, eT, ?_, eT.finish, h103, fun hn' => ?_, fun X Y hs => ?_⟩
  · unfold phACost; simp only [List.length_cons, List.length_nil] at *; omega
  · rw [hOK, hnoneA hn']
  · obtain ⟨hok, -, -, hC, hp, hS⟩ := hsomeA X Y hs
    refine ⟨by rw [hOK, hok]; norm_num, by rw [hSR, hS], by rw [hPR, hp], fun i j => ?_⟩
    have hm7 : σ7.mem = σ4.mem := rfl
    rw [hm7, hm4]
    have := updMany_addr (m := σ3.mem) (k := 0) (o := 0) (f := fun z => σA.mem (addr 47 z))
      (z := n * n) (z' := (i : ℕ) * n + j) (idx_lt n i j)
    rw [zero_add] at this
    rw [show ((i : ℕ) * n + j : ℕ) = (i : ℕ) * n + (j : ℕ) from rfl] at this
    rw [this, ← hC i j]
    rfl

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_rat =====
section

/-! RAMTOP: every `const` of the top-level program is rational. -/

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt

noncomputable section

def IsRatR (x : ℝ) : Prop := ∃ q : ℚ, x = (q : ℝ)
theorem ratInstr_const (d : ℕ) (c : ℝ) : RatInstr (.const d c) ↔ IsRatR c := Iff.rfl
@[simp] theorem ratInstr_add (d i j : ℕ) : RatInstr (.add d i j) ↔ True := Iff.rfl
@[simp] theorem ratInstr_sub (d i j : ℕ) : RatInstr (.sub d i j) ↔ True := Iff.rfl
@[simp] theorem ratInstr_mul (d i j : ℕ) : RatInstr (.mul d i j) ↔ True := Iff.rfl
@[simp] theorem ratInstr_div (d i j : ℕ) : RatInstr (.div d i j) ↔ True := Iff.rfl
@[simp] theorem ratInstr_load (d q : ℕ) : RatInstr (.load d q) ↔ True := Iff.rfl
@[simp] theorem ratInstr_store (q i : ℕ) : RatInstr (.store q i) ↔ True := Iff.rfl
@[simp] theorem ratInstr_pset (q : ℕ) (c : ℤ) : RatInstr (.pset q c) ↔ True := Iff.rfl
@[simp] theorem ratInstr_pcopy (q q' : ℕ) : RatInstr (.pcopy q q') ↔ True := Iff.rfl
@[simp] theorem ratInstr_pinc (q : ℕ) : RatInstr (.pinc q) ↔ True := Iff.rfl
@[simp] theorem ratInstr_pdec (q : ℕ) : RatInstr (.pdec q) ↔ True := Iff.rfl
@[simp] theorem isRatR_ratCast (q : ℚ) : IsRatR (q : ℝ) := ⟨q, rfl⟩
@[simp] theorem isRatR_natCast (k : ℕ) : IsRatR (k : ℝ) := ⟨k, by simp⟩
@[simp] theorem isRatR_intCast (k : ℤ) : IsRatR (k : ℝ) := ⟨k, by simp⟩
@[simp] theorem isRatR_ofNat (k : ℕ) [k.AtLeastTwo] : IsRatR (no_index (OfNat.ofNat k : ℝ)) :=
  ⟨k, by rw [Rat.cast_natCast]; exact (Nat.cast_ofNat).symm⟩
@[simp] theorem isRatR_zero : IsRatR 0 := ⟨0, by simp⟩
@[simp] theorem isRatR_one : IsRatR 1 := ⟨1, by simp⟩
@[simp] theorem isRatR_neg {x : ℝ} (h : IsRatR x) : IsRatR (-x) := by
  obtain ⟨q, rfl⟩ := h; exact ⟨-q, by simp⟩
@[simp] theorem isRatR_add {x y : ℝ} (hx : IsRatR x) (hy : IsRatR y) : IsRatR (x + y) := by
  obtain ⟨q, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; exact ⟨q + r, by simp⟩
@[simp] theorem isRatR_sub {x y : ℝ} (hx : IsRatR x) (hy : IsRatR y) : IsRatR (x - y) := by
  obtain ⟨q, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; exact ⟨q - r, by simp⟩
@[simp] theorem isRatR_mul {x y : ℝ} (hx : IsRatR x) (hy : IsRatR y) : IsRatR (x * y) := by
  obtain ⟨q, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; exact ⟨q * r, by simp⟩
@[simp] theorem isRatR_div {x y : ℝ} (hx : IsRatR x) (hy : IsRatR y) : IsRatR (x / y) := by
  obtain ⟨q, rfl⟩ := hx; obtain ⟨r, rfl⟩ := hy; exact ⟨q / r, by simp⟩
@[simp] theorem isRatR_inv {x : ℝ} (hx : IsRatR x) : IsRatR x⁻¹ := by
  obtain ⟨q, rfl⟩ := hx; exact ⟨q⁻¹, by simp⟩
@[simp] theorem isRatR_pow {x : ℝ} (hx : IsRatR x) (k : ℕ) : IsRatR (x ^ k) := by
  obtain ⟨q, rfl⟩ := hx; exact ⟨q ^ k, by simp⟩

@[simp] theorem isRatR_two : IsRatR (2 : ℝ) := ⟨2, by simp⟩
@[simp] theorem isRatR_two_pow (k : ℕ) : IsRatR ((2 : ℝ) ^ k) := ⟨2 ^ k, by simp⟩

@[simp] theorem ratStmt_rep (m : ℕ) (i : RAMInstr) (h : RatInstr i) : RatStmt (SC.rep m i) :=
  RatStmt.seqs fun s hs => by
    obtain ⟨-, rfl⟩ := List.mem_replicate.1 hs; exact h

@[simp] theorem ratStmt_stepCode (ps : List ℕ) : RatStmt (seqs (List.map op (stepCode ps))) :=
  RatStmt.seqs fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    simp only [stepCode, List.mem_flatMap, List.mem_replicate] at hi
    obtain ⟨q, -, -, rfl⟩ := hi
    trivial

theorem ratStmt_phA (s : ℕ) : RatStmt (phA s) := by
  simp [RatStmt, ratInstr_const, phA, cpyC, SC.phaseA, ops, Stmt.seqs, copyReg, realToPtr, mapLoop, forUp, stepAll, stepCode,
   SC.setupCode, SC.sspCode, SC.finalCode, SC.incLoop, SC.mateInit, SC.phaseCode, SC.bfCode, SC.xyLoop, SC.precCode, SC.roundLoop, SC.sCode, SC.storeArr, SC.initLoop, SC.runLoop, SC.chooseCode, SC.walkCode, SC.xyBody, SC.factLoop, SC.clogLoop, SC.rowInner, SC.prodLoop, SC.ptrArr, SC.initBody, SC.bfRoundCode, SC.colBody, SC.copyLoop, SC.stepCode, SC.loadArr, SC.safeInv, SC.clogBody, SC.roundBody, SC.ptrToReal, SC.copyBody, SC.relaxOuter, SC.levLoop, SC.freeLoop, SC.candCode, SC.stepBody, SC.loadIn, SC.ceilCode, SC.relaxInner, SC.levBody, SC.freeBody, SC.takeCode, SC.predLoop, SC.foundCode, SC.ptrIn, SC.posCode, SC.relaxBody, SC.matchTest, SC.predBody, SC.expBody, SC.bitBody, SC.arcCode, SC.testCode, SC.ptrSubN, SC.t2Code, SC.decLoop, SC.t3Code, SC.t4Code, SC.setFound]

theorem ratStmt_topProg (s : ℕ) (evalSub expSub : Stmt) (hE : RatStmt evalSub) (hX : RatStmt expSub) :
    RatStmt (topProg s (phA s) evalSub expSub) := by
  simp [RatStmt, ratInstr_const, ratStmt_phA, topProg, outOps, setupB, phaseBProg, ops, Stmt.seqs, copyReg, realToPtr, hE, hX, eqSel, floorInt, bBody, fBody, scanBody, stepAll, updBody, advanceProg, forLoop, forUp, rowFoldProg, selProg, bPass, degProg, fixPass, recProg, scanProg, tmPass, updPass, corrProg, floorNat, noneProg, stageABC, stageE, finalProg, initProg, loopProg, paramProg, transProg, pow2Prog, ceilNat, roundProg, mapLoop, clogProg]

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_free =====
section

/-! RAMTOP: `evalSub`/`expSub` never write register 101 and have rational constants. -/
namespace DetPermanentApprox.RAM
open SmaleNinth Stmt
noncomputable section

theorem regFree_seqs_iff (r : ℕ) (l : List Stmt) :
    regFree r (seqs l) = true ↔ ∀ x ∈ l, regFree r x = true := by
  induction l with
  | nil => simp [Stmt.seqs, regFree]
  | cons a l ih => simp [Stmt.seqs, regFree, ih]

theorem regFree_op_iff (r : ℕ) (i : RAMInstr) : regFree r (op i) = true ↔ instrDst i ≠ some r := by
  simp [regFree]
theorem regFree_seq_iff (r : ℕ) (a b : Stmt) : regFree r (seq a b) = true ↔ regFree r a = true ∧ regFree r b = true := by
  simp [regFree]
theorem regFree_ifle_iff (r q : ℕ) (a b : Stmt) : regFree r (ifle q a b) = true ↔ regFree r a = true ∧ regFree r b = true := by
  simp [regFree]
theorem regFree_ifple_iff (r q q' : ℕ) (a b : Stmt) : regFree r (ifple q q' a b) = true ↔ regFree r a = true ∧ regFree r b = true := by
  simp [regFree]
theorem regFree_whileGt_iff (r q : ℕ) (a : Stmt) : regFree r (whileGt q a) = true ↔ regFree r a = true := by
  simp [regFree]
theorem regFree_whilePgt_iff (r q q' : ℕ) (a : Stmt) : regFree r (whilePgt q q' a) = true ↔ regFree r a = true := by
  simp [regFree]
theorem regFree_ops_iff (r : ℕ) (l : List RAMInstr) :
    regFree r (ops l) = true ↔ ∀ i ∈ l, ¬ instrDst i = some r := by
  simp [ops, regFree_seqs_iff, regFree_op_iff]
theorem regFree_skip (r : ℕ) : regFree r skip = true := rfl

@[simp] theorem instrDst_const (d : ℕ) (c : ℝ) : instrDst (.const d c) = some d := rfl
@[simp] theorem instrDst_add (d i j : ℕ) : instrDst (.add d i j) = some d := rfl
@[simp] theorem instrDst_sub (d i j : ℕ) : instrDst (.sub d i j) = some d := rfl
@[simp] theorem instrDst_mul (d i j : ℕ) : instrDst (.mul d i j) = some d := rfl
@[simp] theorem instrDst_div (d i j : ℕ) : instrDst (.div d i j) = some d := rfl
@[simp] theorem instrDst_load (d q : ℕ) : instrDst (.load d q) = some d := rfl
@[simp] theorem instrDst_store (q i : ℕ) : instrDst (.store q i) = none := rfl
@[simp] theorem instrDst_pset (q : ℕ) (c : ℤ) : instrDst (.pset q c) = none := rfl
@[simp] theorem instrDst_pcopy (q q' : ℕ) : instrDst (.pcopy q q') = none := rfl
@[simp] theorem instrDst_pinc (q : ℕ) : instrDst (.pinc q) = none := rfl
@[simp] theorem instrDst_pdec (q : ℕ) : instrDst (.pdec q) = none := rfl

@[simp] theorem stepCode_free (ps : List ℕ) (r : ℕ) : ∀ i ∈ stepCode ps, ¬ instrDst i = some r := by
  intro i hi
  simp only [stepCode, List.mem_flatMap, List.mem_replicate] at hi
  obtain ⟨q, -, -, rfl⟩ := hi; simp

@[simp] theorem stepCode_free' (ps : List ℕ) (r : ℕ) :
    (∀ i ∈ stepCode ps, ¬ instrDst i = some r) = True := eq_true (stepCode_free ps r)

theorem stream_free (dst : ℕ → ℤ) (r : ℕ) (hr : r ≠ 300) :
    ∀ k, ∀ i ∈ BG.stream dst k, ¬ instrDst i = some r
  | 0 => by simp [BG.stream]
  | k + 1 => by
    intro i hi
    simp only [BG.stream, List.mem_append] at hi
    rcases hi with hi | hi
    · exact stream_free dst r hr k i hi
    · simp only [BG.sblk, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil] at hi
      rcases hi with ((rfl | rfl | rfl | h) | ⟨-, rfl⟩) <;> simp_all [Ne.symm hr]

@[simp] theorem stream_free' (dst : ℕ → ℤ) (r : ℕ) (hr : r ≠ 300) (k : ℕ) :
    (∀ i ∈ BG.stream dst k, ¬ instrDst i = some r) = True := eq_true (stream_free dst r hr k)

@[simp] theorem regFree_mcode (ad : ℕ → ℤ) (q r1 r2 : ℕ) (L : List SL.MI) (r : ℕ) (h : r ≠ r1) (h2 : r ≠ r2) :
    regFree r (SL.mcode ad q r1 r2 L) = true := by
  rw [SL.mcode, regFree_seqs_iff]
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  cases i with
  | cst d c => simp [SL.MI.toStmt, regFree_seqs_iff, regFree_op_iff, Ne.symm h]
  | bin o d a b =>
    cases o <;> simp [SL.MI.toStmt, SL.BOp.instr, regFree_seqs_iff, regFree_op_iff, Ne.symm h, Ne.symm h2]

theorem ratStmt_mcode (ad : ℕ → ℤ) (q r1 r2 : ℕ) (L : List SL.MI) :
    RatStmt (SL.mcode ad q r1 r2 L) := by
  rw [SL.mcode]; refine RatStmt.seqs fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  cases i with
  | cst d c => simp [SL.MI.toStmt, RatStmt, ratInstr_const, Stmt.seqs]
  | bin o d a b => cases o <;> simp [SL.MI.toStmt, SL.BOp.instr, RatStmt, Stmt.seqs]

attribute [local simp] regFree_seqs_iff regFree_op_iff regFree_seq_iff regFree_ifle_iff
  regFree_ifple_iff regFree_ops_iff regFree_whileGt_iff regFree_whilePgt_iff regFree_skip

@[simp] theorem regFree_pdecs (r q k : ℕ) : regFree r (EV.pdecs q k) = true := by
  simp [EV.pdecs, EV.blk]

@[simp] theorem regFree_guardG (r pb k : ℕ) (s : Stmt) :
    ∀ l, regFree r (EV.guardG pb k l s) = regFree r s
  | 0 => rfl
  | l + 1 => by simp [EV.guardG, regFree, regFree_guardG r pb k s l]

theorem regFree_addAll (r T R : ℕ) (h : r ≠ T) (ps : List ℕ) : regFree r (EV.addAll T R ps) = true := by
  rw [EV.addAll, regFree_seqs_iff]
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  simp [EV.addAt, EV.blk, Ne.symm h]

theorem regFree_gen (r pb rb kM m o : ℕ) (hr : r < rb) :
    ∀ d κ, regFree r (EV.gen pb rb kM m o κ d) = true
  | 0, κ => by
    simp [EV.gen, EV.leafS, regFree_addAll r rb _ (by omega)]
  | d + 1, κ => by
    have ih := regFree_gen r pb rb kM m o hr d (κ + 1)
    simp +contextual [EV.gen, EV.initK, EV.rowBody, EV.colBody, EV.blk, EV.rP, ih, or_imp,
      forall_and]
    omega

theorem regFree_stages (r pb rb kC kM kDM m : ℕ) (hr : r < rb) :
    ∀ k, regFree r (EV.stages pb rb kC kM kDM m k) = true
  | 0 => rfl
  | k + 1 => by
    have ih := regFree_stages r pb rb kC kM kDM m hr k
    simp +contextual [EV.stages, EV.stage, EV.fillL, EV.blk, EV.rP, ih, regFree_gen r pb rb kM m _ hr,
      or_imp, forall_and]
    omega

theorem regFree_expSub (s : ℕ) : regFree 101 (BG.expSub s) = true := by
  simp +contextual [or_imp, forall_and, BG.expSub, Num.expUp, forLoop, copyReg, forUp, stepAll, BG.cntBody]

theorem regFree_evalSub (s : ℕ) : regFree 101 (BG.evalSub s) = true := by
  simp +contextual [or_imp, forall_and, BG.evalSub, forLoop, copyReg, forUp, stepAll, BG.preM, BG.preD, BG.vbody, regFree_stages _ _ _ _ _ _ _ (by norm_num : 101 < 400), EV.blk, EV.pdecs, regFree_stages _ _ _ _ _ _ _ (by norm_num : 101 < 400), EV.wcol, EV.advance, regFree_stages _ _ _ _ _ _ _ (by norm_num : 101 < 400), EV.wrow, regFree_stages _ _ _ _ _ _ _ (by norm_num : 101 < 400), EV.wloop, mapLoop, BG.copyC, BG.sqLoop, EV.evalProg, Num.numVal, Num.numDer]

theorem ratStmt_seqs_iff (l : List Stmt) : RatStmt (seqs l) ↔ ∀ x ∈ l, RatStmt x := by
  induction l with
  | nil => simp [Stmt.seqs, RatStmt]
  | cons a l ih => simp [Stmt.seqs, RatStmt, ih]

theorem ratStmt_ops_iff (l : List RAMInstr) : RatStmt (ops l) ↔ ∀ i ∈ l, RatInstr i := by
  simp [ops, ratStmt_seqs_iff, RatStmt]

@[simp] theorem ratStmt_pdecs (q k : ℕ) : RatStmt (EV.pdecs q k) := by
  simp [EV.pdecs, EV.blk, ratStmt_seqs_iff, RatStmt]

@[simp] theorem ratStmt_guardG (pb k : ℕ) (s : Stmt) :
    ∀ l, RatStmt (EV.guardG pb k l s) ↔ RatStmt s
  | 0 => Iff.rfl
  | l + 1 => by simp [EV.guardG, RatStmt, ratStmt_guardG pb k s l]

theorem ratStmt_addAll (T R : ℕ) (ps : List ℕ) : RatStmt (EV.addAll T R ps) := by
  rw [EV.addAll, ratStmt_seqs_iff]
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  simp [EV.addAt, EV.blk, ratStmt_seqs_iff, RatStmt]

theorem ratStmt_gen (pb rb kM m o : ℕ) : ∀ d κ, RatStmt (EV.gen pb rb kM m o κ d)
  | 0, κ => by simp [EV.gen, EV.leafS, ratStmt_addAll, RatStmt]
  | d + 1, κ => by
    have ih := ratStmt_gen pb rb kM m o d (κ + 1)
    simp [EV.gen, EV.initK, EV.rowBody, EV.colBody, EV.blk, ih, RatStmt, ratStmt_seqs_iff, ratInstr_const]

theorem ratStmt_stages (pb rb kC kM kDM m : ℕ) : ∀ k, RatStmt (EV.stages pb rb kC kM kDM m k)
  | 0 => trivial
  | k + 1 => by
    have ih := ratStmt_stages pb rb kC kM kDM m k
    simp [EV.stages, EV.stage, EV.fillL, EV.blk, ih, ratStmt_gen, RatStmt, ratStmt_seqs_iff, ratInstr_const]

theorem ratInstr_stream (dst : ℕ → ℤ) : ∀ k, ∀ i ∈ BG.stream dst k, RatInstr i
  | 0 => by simp [BG.stream]
  | k + 1 => by
    intro i hi
    simp only [BG.stream, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ratInstr_stream dst k i hi
    · simp only [BG.sblk, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil] at hi
      rcases hi with ((rfl | rfl | rfl | h) | ⟨-, rfl⟩) <;> simp_all

@[simp] theorem ratInstr_stream' (dst : ℕ → ℤ) (k : ℕ) :
    (∀ i ∈ BG.stream dst k, RatInstr i) = True := eq_true (ratInstr_stream dst k)

@[simp] theorem ratInstr_stepCode' (ps : List ℕ) :
    (∀ i ∈ stepCode ps, RatInstr i) = True := eq_true (by
  intro i hi
  simp only [stepCode, List.mem_flatMap, List.mem_replicate] at hi
  obtain ⟨q, -, -, rfl⟩ := hi; trivial)

theorem ratStmt_expSub (s : ℕ) : RatStmt (BG.expSub s) := by
  simp +contextual [ratStmt_seqs_iff, ratStmt_ops_iff, RatStmt, ratInstr_const, or_imp, forall_and, BG.expSub, Num.expUp, forLoop, copyReg, forUp, stepAll, BG.cntBody]

theorem ratStmt_evalSub (s : ℕ) : RatStmt (BG.evalSub s) := by
  simp +contextual [ratStmt_seqs_iff, ratStmt_ops_iff, RatStmt, ratInstr_const, or_imp, forall_and, BG.evalSub, forLoop, forUp, stepAll, BG.preM, BG.preD, BG.vbody, ratStmt_stages, EV.blk, EV.pdecs, EV.wcol, EV.advance, EV.wrow, EV.wloop, mapLoop, BG.copyC, BG.sqLoop, EV.evalProg, Num.numVal, Num.numDer, ratStmt_mcode]

theorem ratStmt_top (s : ℕ) : RatStmt (topProg s (phA s) (BG.evalSub s) (BG.expSub s)) :=
  ratStmt_topProg s _ _ (ratStmt_evalSub s) (ratStmt_expSub s)

theorem rationalProgram_top (s : ℕ) :
    Main.RationalProgram (mainProgram (topProg s (phA s) (BG.evalSub s) (BG.expSub s))) :=
  rationalProgram_mainProgram (ratStmt_top s)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_exec =====
section

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main

/-- The straight-line output step. -/
theorem out_exec {okR : ℝ → Prop} {okP : ℤ → Prop} (pre : List RAMInstr) (σ : St)
    (hσ : RegBound okR okP σ) (hpre : OpsOK okR okP pre σ) (hm1 : okP (-1)) :
    Exec (RegBound okR okP) (ops (pre ++ outOps)) σ (runOps (pre ++ outOps) σ) (pre.length + 2) ∧
    (runOps (pre ++ outOps) σ).mem (-1) = (runOps pre σ).regs 2 ∧
    RegBound okR okP (runOps (pre ++ outOps) σ) := by
  have hb := RegBound.run_ops pre hσ hpre
  have hok : OpsOK okR okP (pre ++ outOps) σ := by
    clear hb
    induction pre generalizing σ with
    | nil => simp [outOps, OpsOK, WOK, hm1]
    | cons i l ih =>
      simp only [List.cons_append, OpsOK_cons] at hpre ⊢
      exact ⟨hpre.1, ih _ (hσ.op_eff hpre.1) hpre.2⟩
  have e := exec_ops hσ hok
  have hr : ∀ l σ, runOps (l ++ outOps) σ = runOps outOps (runOps l σ) := by
    intro l; induction l with
    | nil => intro σ; rfl
    | cons i l ih => intro σ; simp [ih]
  refine ⟨by simpa [outOps] using e, ?_, RegBound.run_ops _ hσ hok⟩
  rw [hr]; simp [outOps, runOps, update]

/-- **Top-level program.** On a nonnegative real input matrix, `topProg` writes `algOut s A`
into the output cell, within `topCost` steps (for `n ≥ 2`; at most 20 steps for `n ≤ 1`). -/
theorem top_exec {okR : ℝ → Prop} {okP : ℤ → Prop} (s : ℕ) {phA evalSub expSub : Stmt}
    {Ta Teval Texp : ℕ → ℕ} {GB : ℕ → ℝ} {OKA : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop}
    (hPA : PhaseASpec okR okP phA s Ta OKA)
    (hfE : regFree 101 evalSub = true) (hfX : regFree 101 expSub = true)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA0 : ∀ i j, 0 ≤ A i j) (hoka : 2 ≤ n → OKA A)
    (hok : TopOK okR okP s evalSub expSub Teval Texp GB A) :
    ∃ σ' t, Exec (RegBound okR okP) (topProg s phA evalSub expSub) (initSt (matrixInput A)) σ' t ∧
      σ'.mem (-1) = Alg.algOut s A ∧ t ≤ 20 + (if 2 ≤ n then topCost s Ta Teval Texp GB n else 0) := by
  obtain ⟨hR0, hR1, hP0, hP1, hPm1, hRPn, hRA, hRn1, hRout, hRsome⟩ := hok
  set σ0 := initSt (matrixInput A) with hσ0def
  have hb0 : RegBound okR okP σ0 :=
    initSt_regBound A hR0 (by simpa using (hRPn n (by omega)).1) hRA hP0
  -- read n
  have hokA : OpsOK okR okP [.pset 1 0, .load 1 1] σ0 := by simp [OpsOK, WOK, hP0]
  have e0 := exec_ops hb0 hokA
  set σ1 := runOps [.pset 1 0, .load 1 1] σ0 with hσ1def
  have hb1 : RegBound okR okP σ1 := RegBound.run_ops _ hb0 hokA
  have hm1 : σ1.mem = σ0.mem := by simp [σ1, runOps]
  have h1n : σ1.regs 1 = n := by
    simp [σ1, runOps, update]; exact initSt_mem_zero A
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨e, hout, -⟩ := out_exec (okR := okR) (okP := okP) [.const 2 1] σ1 hb1
      (by simp [OpsOK, WOK, hR1]) hPm1
    have eD := Exec.ifleT (r := 1) (b := seqs [ops [.const 2 1, .sub 3 1 2],
        ifle 3 (ops ([.pset 1 1, .load 2 1] ++ outOps))
          (seqs [phA, ifle 100 (ops ([.const 2 0] ++ outOps))
            (seqs [setupB s, phaseBProg s evalSub expSub, ops ([.div 2 223 101] ++ outOps)])])])
      (by rw [h1n]; simp) e
    refine ⟨_, _, Exec.seqs_cons e0 (Exec.seqs_cons eD (Exec.seqs_nil eD.finish)), ?_, by simp⟩
    rw [hout, algOut_zero]; simp [runOps, update]
  have hn1 : ¬ σ1.regs 1 ≤ 0 := by rw [h1n]; simp only [not_le]; exact_mod_cast Nat.pos_of_ne_zero hn0
  have hokB : OpsOK okR okP [.const 2 1, .sub 3 1 2] σ1 := by
    simp [OpsOK, WOK, hR1, update, h1n, hRn1]
  have e1 := exec_ops hb1 hokB
  set σ2 := runOps [.const 2 1, .sub 3 1 2] σ1 with hσ2def
  have hb2 : RegBound okR okP σ2 := RegBound.run_ops _ hb1 hokB
  have hm2 : σ2.mem = σ0.mem := by simp [σ2, runOps, hm1]
  have h3 : σ2.regs 3 = (n : ℝ) - 1 := by simp [σ2, runOps, update, h1n]
  by_cases hn1' : n = 1
  · subst hn1'
    have hp1 : σ2.ptrs 1 = 1 → σ2.mem 1 = A 0 0 := fun _ => by
      rw [hm2]; have := initSt_mem_entry A 0 0; simpa using this
    obtain ⟨e, hout, -⟩ := out_exec (okR := okR) (okP := okP) [.pset 1 1, .load 2 1] σ2 hb2
      (by simp [OpsOK, WOK, hP1]) hPm1
    have eB := Exec.ifleT (r := 3) (b := seqs [phA, ifle 100 (ops ([.const 2 0] ++ outOps))
      (seqs [setupB s, phaseBProg s evalSub expSub, ops ([.div 2 223 101] ++ outOps)])])
      (by rw [h3]; simp) e
    have eC := Exec.seqs_cons e1 (Exec.seqs_cons eB (Exec.seqs_nil eB.finish))
    have eD := Exec.ifleF (a := ops ([.const 2 1] ++ outOps)) hn1 eC
    refine ⟨_, _, Exec.seqs_cons e0 (Exec.seqs_cons eD (Exec.seqs_nil eD.finish)), ?_, by simp⟩
    rw [hout, algOut_one]
    simp [runOps, update]
    rw [hm2]; have := initSt_mem_entry A 0 0; simpa using this
  have hn2 : 2 ≤ n := by omega
  have h3' : ¬ σ2.regs 3 ≤ 0 := by
    rw [h3]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  -- phase A
  obtain ⟨σ3, t3, e3, ht3, hb3, h103, hnone, hsome⟩ := hPA n hn2 A hA0 (hoka hn2) σ2 hb2
    (by rw [hm2]; exact initSt_mem_zero A) (fun i j => by rw [hm2]; exact initSt_mem_entry A i j)
  rcases hsc : Alg.scaling A with _ | ⟨X, Y⟩
  · -- failure: output 0
    have hf := hnone hsc
    obtain ⟨e, hout, -⟩ := out_exec (okR := okR) (okP := okP) [.const 2 0] σ3 hb3
      (by simp [OpsOK, WOK, hR0]) hPm1
    have eI := Exec.ifleT (r := 100) (b := seqs [setupB s, phaseBProg s evalSub expSub,
      ops ([.div 2 223 101] ++ outOps)]) hf e
    have eA := Exec.seqs_cons e3 (Exec.seqs_cons eI (Exec.seqs_nil eI.finish))
    have eB := Exec.ifleF (a := ops ([.pset 1 1, .load 2 1] ++ outOps)) h3' eA
    have eC := Exec.seqs_cons e1 (Exec.seqs_cons eB (Exec.seqs_nil eB.finish))
    have eD := Exec.ifleF (a := ops ([.const 2 1] ++ outOps)) hn1 eC
    refine ⟨_, _, Exec.seqs_cons e0 (Exec.seqs_cons eD (Exec.seqs_nil eD.finish)), ?_, ?_⟩
    · rw [hout, algOut_none s hn2 A hsc]; simp [runOps, update]
    · rw [if_pos hn2]; unfold topCost; simp; omega
  · obtain ⟨hflag, h101, h102, hC⟩ := hsome X Y hsc
    obtain ⟨hRpar, Xok, PB, hEval, hExp, hPB, hP, hXok, hOK, hRc, hRv, hRk, hRt⟩ := hRsome X Y hn2 hsc
    set p := Alg.precision n s
    set C := Alg.roundUp (Alg.scaleMatrix A X Y) p
    obtain ⟨σ4, t4, e4, hb4, ⟨hm4, hr4, hp200, hp201, h208, h209, h210, h211, h212⟩, ht4⟩ :=
      setupB_spec n p s σ3 hb3 h103 h102 hR0 hR1 (fun k hk => (hRPn k hk).1)
        (fun k hk => (hRPn k hk).2) hRpar
    obtain ⟨σ5, t5, e5, ⟨hb5, h223⟩, ht5⟩ := phaseB_spec C p s hEval hExp hPB hP hXok hOK hRc hR0 hR1 hRv
      hRk hRt σ4 hb4 (fun i j => by rw [hm4]; exact hC i j) hp200 hp201 h208 h209 h210 h211 h212 σ4 rfl
    have h101' : σ5.regs 101 = (∏ i, X i) * ∏ j, Y j := by
      rw [e5.regs_frame (regFree_phaseBProg s hfE hfX), hr4 101 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), h101]
    obtain ⟨hpos, -⟩ := (Alg.phaseA_correct A hA0 s).2 X Y hsc |>.imp id id
    obtain ⟨hXp, hYp, -⟩ := (Alg.phaseA_correct A hA0 s).2 X Y hsc
    have hS : (∏ i, X i) * ∏ j, Y j ≠ 0 := by
      have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hXp i
      have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hYp j
      positivity
    have hval : σ5.regs 223 / σ5.regs 101 = Alg.algOut s A := by
      rw [h223, h101', algOut_some s hn2 A hsc]
    obtain ⟨e, hout, -⟩ := out_exec (okR := okR) (okP := okP) [.div 2 223 101] σ5 hb5
      (by simp [OpsOK, WOK]; exact ⟨by rw [hval]; exact hRout, by rw [h101']; exact hS⟩) hPm1
    have eS := Exec.seqs_cons e4 (Exec.seqs_cons e5 (Exec.seqs_cons e (Exec.seqs_nil e.finish)))
    have eI := Exec.ifleF (a := ops ([.const 2 0] ++ outOps)) hflag eS
    have eA := Exec.seqs_cons e3 (Exec.seqs_cons eI (Exec.seqs_nil eI.finish))
    have eB := Exec.ifleF (a := ops ([.pset 1 1, .load 2 1] ++ outOps)) h3' eA
    have eC := Exec.seqs_cons e1 (Exec.seqs_cons eB (Exec.seqs_nil eB.finish))
    have eD := Exec.ifleF (a := ops ([.const 2 1] ++ outOps)) hn1 eC
    refine ⟨_, _, Exec.seqs_cons e0 (Exec.seqs_cons eD (Exec.seqs_nil eD.finish)), ?_, ?_⟩
    · rw [hout]; simp [runOps, update]; exact hval
    · rw [if_pos hn2]; unfold topCost; rw [show Alg.precision n s = p from rfl]; simp; omega

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_btdata =====
section
-- RAMTOP copy of Sol_BTRACE_data.lean, re-pointed at the BGLUE copies of the RAMOPT chain.

/-!
BTRACE: dyadic structure of the data of phase B (entries of `C`, iterates `x`, degrees,
products) and the resulting length bounds.
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.RAM

noncomputable section

variable {n : ℕ}

/-- Common denominator exponent of all iterates. -/
def EX (n p s : ℕ) : ℕ :=
  Alg.rounds n p s * (Alg.stepExp n p s + Alg.gradPrec n p s) + 2 * Alg.boxInt n p s
/-- Numerator exponent of all iterates. -/
def XF (n p s : ℕ) : ℕ := EX n p s + 2 * Alg.boxInt n p s
/-- Length of an iterate. -/
def Lx (n p s : ℕ) : ℕ := EX n p s + XF n p s + 2
/-- Length of degrees and of the partial sums of the degree computation. -/
def LD (n p s : ℕ) : ℕ := (p + EX n p s + EX n p s) + (p + XF n p s + XF n p s + n) + 2
/-- Length of products of at most `2n` iterates. -/
def LP (n p s : ℕ) : ℕ := 2 * n * EX n p s + 2 * n * XF n p s + 2

theorem x_dy (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (hk : k ≤ Alg.rounds n p s)
    (z : Vertex n) : DyB (EX n p s) (XF n p s) ((trajectory C p s k).x z : ℝ) := by
  have hd := trajectory_x_dyadic C p s k z
  obtain ⟨h1, h2⟩ := trajectory_x_box C p s k z
  have hpos := trajectory_x_pos C p s k z
  have habs : |(trajectory C p s k).x z| ≤ 2 ^ (2 * Alg.boxInt n p s) := by
    rw [abs_of_pos hpos]; exact h2
  have := DyB.of_rat hd habs
  refine this.mono ?_ ?_
  · unfold EX; have := Nat.mul_le_mul_right (Alg.stepExp n p s + Alg.gradPrec n p s) hk; omega
  · unfold XF EX; have := Nat.mul_le_mul_right (Alg.stepExp n p s + Alg.gradPrec n p s) hk; omega

theorem C_dy {C : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} (hC : RoundedData C p) (i j : Fin n) :
    DyB p p (C i j : ℝ) := by
  obtain ⟨k, hk⟩ := hC.2.1 i j
  have h := DyB.of_rat (E := p) (M := 0) (q := C i j) ⟨k, by rw [hk]; push_cast; rfl⟩
    (by rw [abs_of_nonneg (hC.1 i j).1]; simpa using (hC.1 i j).2)
  simpa using h

theorem memC0 {C : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} (hC : RoundedData C p) {m : ℤ → ℝ}
    (hm : CRep n 0 1 C m) {i j : ℕ} (hi : i < n) (hj : j < n) :
    DyB p p (m (addr 0 (i * n + j))) := by
  have := (hm ⟨i, hi⟩ ⟨j, hj⟩).1
  simp only at this; rw [this]; exact C_dy hC _ _

theorem memC1 {C : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} (hC : RoundedData C p) {m : ℤ → ℝ}
    (hm : CRep n 0 1 C m) {i j : ℕ} (hi : i < n) (hj : j < n) :
    DyB p p (m (addr 1 (i * n + j))) := by
  have := (hm ⟨j, hj⟩ ⟨i, hi⟩).2
  simp only at this; rw [this]; exact C_dy hC _ _

theorem memX {x : Vertex n → ℚ} {E F : ℕ} (hx : ∀ z, DyB E F (x z : ℝ)) {m : ℤ → ℝ}
    (hm : XRep n 2 x m) {k : ℕ} (hk : k < 2 * n) : DyB E F (m (addr 2 k)) := by
  rw [hm k hk]; exact hx _

/-- Degrees of the support graph at dyadic iterates. -/
theorem deg_dy {C : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} (hC : RoundedData C p) {x : Vertex n → ℚ}
    {E F : ℕ} (hx : ∀ z, DyB E F (x z : ℝ)) (z : Vertex n) :
    DyB (p + E + E) (p + F + F + n) (Alg.degreeQ C x z : ℝ) := by
  rcases z with i | j
  · simp only [Alg.degreeQ]; push_cast
    have := DyB.sumFin (Finset.univ : Finset (Fin n))
      (fun j => (C i j : ℝ) * (x (Sum.inl i) : ℝ) * (x (Sum.inr j) : ℝ))
      (fun j _ => ((C_dy hC i j).mul (hx _)).mul (hx _))
    simpa using this
  · simp only [Alg.degreeQ]; push_cast
    have := DyB.sumFin (Finset.univ : Finset (Fin n))
      (fun i => (C i j : ℝ) * (x (Sum.inl i) : ℝ) * (x (Sum.inr j) : ℝ))
      (fun i _ => ((C_dy hC i j).mul (hx _)).mul (hx _))
    simpa using this

theorem pairWeight_dy {C : Matrix (Fin n) (Fin n) ℚ} {p : ℕ} (hC : RoundedData C p)
    {x : Vertex n → ℚ} {E F : ℕ} (hx : ∀ z, DyB E F (x z : ℝ)) (v z : Vertex n) :
    DyB (p + E + E) (p + F + F) (Alg.pairWeight C x v z : ℝ) := by
  rcases v with i | j <;> rcases z with i' | j' <;> simp only [Alg.pairWeight] <;> push_cast <;>
    first
    | exact ((C_dy hC _ _).mul (hx _)).mul (hx _)
    | exact DyB.zero _ _

/-- Products of the first `z` stored iterates. -/
theorem prefix_dy {x : Vertex n → ℚ} {E F : ℕ} (hx : ∀ z, DyB E F (x z : ℝ)) {m : ℤ → ℝ}
    (hm : XRep n 2 x m) {z : ℕ} (hz : z ≤ 2 * n) :
    DyB (z * E) (z * F) (∏ k ∈ Finset.range z, m (addr 2 k)) :=
  DyB.prod _ z fun k hk => memX hx hm (by omega)

theorem prodx_dy {x : Vertex n → ℚ} {E F : ℕ} (hx : ∀ z, DyB E F (x z : ℝ)) :
    DyB ((2 * n) * E) ((2 * n) * F) ((∏ z, x z : ℚ) : ℝ) := by
  push_cast
  have := DyB.prodFin (Finset.univ : Finset (Vertex n)) (fun z => (x z : ℝ)) (fun z _ => hx z)
  have hc : (Finset.univ : Finset (Vertex n)).card = 2 * n := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; ring
  rw [hc] at this; exact this

end

end DetPermanentApprox.RAM.BT

end


