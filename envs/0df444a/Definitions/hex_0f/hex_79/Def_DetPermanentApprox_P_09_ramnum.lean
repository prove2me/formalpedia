-- Prove2me | Definitions.hex_0f.hex_79.Def_DetPermanentApprox_P_09_ramnum
-- name    : DetPermanentApprox_P_09_ramnum
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:18:33.486262+00:00
-- url     : https://prove2.me/theorems/0f79cacf-92df-5fb6-a989-45160afc2547
-- title:
--   Numeric recurrences and exponential on the real RAM
-- statement:
--   Verified real-RAM programs evaluating the scalar recurrences of the surrogate (value and vertex derivatives, from the matching sums) and the Taylor upper estimate $\operatorname{expUpper}$ of the exponential, with explicit costs and bit-length bounds.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_a8.hex_3b.Def_DetPermanentApprox_RAM_Macros
import Definitions.hex_91.hex_a7.Def_DetPermanentApprox_RAM_Bits
import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize
import Definitions.hex_4c.hex_80.Def_DetPermanentApprox_Alg_Eval

-- ===== Sol_RAMNUM_straight =====
section

/-!
# Straight-line memory-to-memory code (worker RAMNUM)

A tiny three-address language over memory *cells* `c : ℕ`, placed in machine memory by an
injective address map `ad : ℕ → ℤ`. Each instruction compiles to 3 (constant) or 7 (binary op)
machine instructions using one scratch pointer `q` and two scratch registers `r1 ≠ r2`.

* `mcode_exec` : execution lemma (generic invariant `RegBound okR okP`), exact cost `mcost L`,
  memory semantics `mrun`, frame conditions.
* `mrun_len` / `MOK_of_len` : if every tracked cell and every constant has rational length `≤ Λ`,
  every written value has length `≤ 4 ^ L.length * Λ`.
-/

namespace DetPermanentApprox.RAM.SL

open SmaleNinth DetPermanentApprox.RAM Stmt Function
open DetPermanentApprox.Main (rationalLength)

/-- Binary operations. -/
inductive BOp | add | sub | mul | div
  deriving DecidableEq

/-- Real semantics of a binary operation. -/
noncomputable def BOp.eval : BOp → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

/-- The machine instruction `r1 := r1 ∘ r2`. -/
def BOp.instr : BOp → ℕ → ℕ → RAMInstr
  | .add, r1, r2 => .add r1 r1 r2
  | .sub, r1, r2 => .sub r1 r1 r2
  | .mul, r1, r2 => .mul r1 r1 r2
  | .div, r1, r2 => .div r1 r1 r2

/-- Memory-to-memory instructions over cells `ℕ`. -/
inductive MI
  /-- `cell d := c` (a rational constant). -/
  | cst (d : ℕ) (c : ℚ)
  /-- `cell d := cell a ∘ cell b`. -/
  | bin (o : BOp) (d a b : ℕ)

namespace MI

/-- Value written by the instruction. -/
noncomputable def val : MI → (ℕ → ℝ) → ℝ
  | cst _ c, _ => (c : ℝ)
  | bin o _ a b, f => o.eval (f a) (f b)

/-- Destination cell. -/
def dst : MI → ℕ
  | cst d _ => d
  | bin _ d _ _ => d

/-- Cells mentioned. -/
def cells : MI → List ℕ
  | cst d _ => [d]
  | bin _ d a b => [d, a, b]

/-- Effect on cell contents. -/
noncomputable def step (i : MI) (f : ℕ → ℝ) : ℕ → ℝ := update f i.dst (i.val f)

/-- Machine cost. -/
def cost : MI → ℕ
  | cst _ _ => 3
  | bin _ _ _ _ => 7

/-- Compiled code. -/
def toStmt (ad : ℕ → ℤ) (q r1 r2 : ℕ) : MI → Stmt
  | cst d c => seqs [op (.const r1 (c : ℝ)), op (.pset q (ad d)), op (.store q r1)]
  | bin o d a b => seqs [op (.pset q (ad a)), op (.load r1 q), op (.pset q (ad b)),
      op (.load r2 q), op (o.instr r1 r2), op (.pset q (ad d)), op (.store q r1)]

/-- Side conditions of one instruction: written value `okR`, used addresses `okP`, legal
division. -/
def ok (okR : ℝ → Prop) (okP : ℤ → Prop) (ad : ℕ → ℤ) (i : MI) (f : ℕ → ℝ) : Prop :=
  okR (i.val f) ∧ (∀ c ∈ i.cells, okP (ad c)) ∧
    (∀ d a b, i = bin .div d a b → f b ≠ 0)

end MI

/-- Run a list of instructions. -/
noncomputable def mrun : List MI → (ℕ → ℝ) → (ℕ → ℝ)
  | [], f => f
  | i :: L, f => mrun L (i.step f)

/-- Total cost. -/
def mcost : List MI → ℕ
  | [] => 0
  | i :: L => i.cost + mcost L

/-- Compiled code of a list. -/
def mcode (ad : ℕ → ℤ) (q r1 r2 : ℕ) (L : List MI) : Stmt := seqs (L.map (MI.toStmt ad q r1 r2))

/-- Side conditions along a run. -/
def MOK (okR : ℝ → Prop) (okP : ℤ → Prop) (ad : ℕ → ℤ) : List MI → (ℕ → ℝ) → Prop
  | [], _ => True
  | i :: L, f => i.ok okR okP ad f ∧ MOK okR okP ad L (i.step f)

@[simp] theorem mrun_nil (f : ℕ → ℝ) : mrun [] f = f := rfl
@[simp] theorem mrun_cons (i : MI) (L : List MI) (f : ℕ → ℝ) : mrun (i :: L) f = mrun L (i.step f) :=
  rfl

theorem mrun_append (L₁ L₂ : List MI) (f : ℕ → ℝ) : mrun (L₁ ++ L₂) f = mrun L₂ (mrun L₁ f) := by
  induction L₁ generalizing f with
  | nil => rfl
  | cons i L ih => exact ih _

theorem mcost_append (L₁ L₂ : List MI) : mcost (L₁ ++ L₂) = mcost L₁ + mcost L₂ := by
  induction L₁ with
  | nil => simp [mcost]
  | cons i L ih => simp [mcost, ih]; omega

theorem mcost_le (L : List MI) : mcost L ≤ 7 * L.length := by
  induction L with
  | nil => simp [mcost]
  | cons i L ih => cases i <;> simp [mcost, MI.cost] <;> omega

theorem MOK_append {okR okP ad} (L₁ L₂ : List MI) (f : ℕ → ℝ) :
    MOK okR okP ad (L₁ ++ L₂) f ↔ MOK okR okP ad L₁ f ∧ MOK okR okP ad L₂ (mrun L₁ f) := by
  induction L₁ generalizing f with
  | nil => simp [MOK]
  | cons i L ih => simp [MOK, ih, and_assoc]

/-- A cell not written by the code keeps its value. -/
theorem mrun_of_not_dst (L : List MI) (f : ℕ → ℝ) (c : ℕ) (h : ∀ i ∈ L, i.dst ≠ c) :
    mrun L f c = f c := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih =>
    simp only [mrun_cons]
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [MI.step, update_of_ne (h i List.mem_cons_self).symm]

/-! ## Execution of one instruction -/

section exec
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- Machine-state relation: cell `c` lives at address `ad c`. -/
def Rel (ad : ℕ → ℤ) (σ : St) (f : ℕ → ℝ) : Prop := ∀ c, σ.mem (ad c) = f c

theorem MI_exec (ad : ℕ → ℤ) (hinj : Injective ad) {q r1 r2 : ℕ} (h12 : r1 ≠ r2) (i : MI)
    {σ : St} {f : ℕ → ℝ} (hσ : RegBound okR okP σ) (hf : Rel ad σ f)
    (hok : i.ok okR okP ad f) :
    ∃ σ', Exec (RegBound okR okP) (i.toStmt ad q r1 r2) σ σ' i.cost ∧ Rel ad σ' (i.step f) ∧
      (∀ x, (∀ c, x ≠ ad c) → σ'.mem x = σ.mem x) ∧
      (∀ r, r ≠ r1 → r ≠ r2 → σ'.regs r = σ.regs r) ∧
      (∀ p, p ≠ q → σ'.ptrs p = σ.ptrs p) := by
  obtain ⟨hR, hP, hD⟩ := hok
  cases i with
  | cst d c =>
    simp only [MI.cells, List.mem_singleton, forall_eq] at hP
    simp only [MI.val] at hR
    have e1 := exec_op' (G := RegBound okR okP) (σ := σ) (isStraight_const r1 c) (by intros; simp)
      hσ (hσ.setReg hR)
    set σ1 := opEff (.const r1 (c : ℝ)) σ
    have h1 : RegBound okR okP σ1 := e1.finish
    have e2 := exec_op' (G := RegBound okR okP) (σ := σ1) (isStraight_pset q (ad d))
      (by intros; simp) h1 (h1.setPtr hP)
    set σ2 := opEff (.pset q (ad d)) σ1
    have h2 : RegBound okR okP σ2 := e2.finish
    have e3 := exec_op' (G := RegBound okR okP) (σ := σ2) (isStraight_store q r1)
      (by intros; simp) h2 (h2.setMem (h2.1 r1))
    refine ⟨_, Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_nil e3.finish))),
      ?_, ?_, ?_, ?_⟩
    · intro c'
      simp only [σ2, σ1, opEff_store, opEff_pset, opEff_const, update_self, MI.step, MI.dst,
        MI.val]
      by_cases hc : c' = d
      · subst hc; simp
      · rw [update_of_ne (hinj.ne hc), update_of_ne hc]; exact hf c'
    · intro x hx
      simp only [σ2, σ1, opEff_store, opEff_pset, opEff_const, update_self]
      rw [update_of_ne (hx d)]
    · intro r hr _; simp [σ2, σ1, update_of_ne hr]
    · intro p hp; simp [σ2, σ1, update_of_ne hp]
  | bin o d a b =>
    simp only [MI.cells, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hP
    obtain ⟨hPd, hPa, hPb⟩ := hP
    simp only [MI.val] at hR
    have e1 := exec_op' (G := RegBound okR okP) (σ := σ) (isStraight_pset q (ad a))
      (by intros; simp) hσ (hσ.setPtr hPa)
    set σ1 := opEff (.pset q (ad a)) σ
    have h1 : RegBound okR okP σ1 := e1.finish
    have e2 := exec_op' (G := RegBound okR okP) (σ := σ1) (isStraight_load r1 q)
      (by intros; simp) h1 (h1.setReg (h1.2.1 _))
    set σ2 := opEff (.load r1 q) σ1
    have h2 : RegBound okR okP σ2 := e2.finish
    have e3 := exec_op' (G := RegBound okR okP) (σ := σ2) (isStraight_pset q (ad b))
      (by intros; simp) h2 (h2.setPtr hPb)
    set σ3 := opEff (.pset q (ad b)) σ2
    have h3 : RegBound okR okP σ3 := e3.finish
    have e4 := exec_op' (G := RegBound okR okP) (σ := σ3) (isStraight_load r2 q)
      (by intros; simp) h3 (h3.setReg (h3.2.1 _))
    set σ4 := opEff (.load r2 q) σ3
    have h4 : RegBound okR okP σ4 := e4.finish
    have hr1 : σ4.regs r1 = f a := by
      simp [σ4, σ3, σ2, σ1, update_of_ne h12, hf a]
    have hr2 : σ4.regs r2 = f b := by
      simp [σ4, σ3, σ2, σ1, hf b]
    have hm4 : σ4.mem = σ.mem := rfl
    have hval : opEff (o.instr r1 r2) σ4 =
        ⟨update σ4.regs r1 (o.eval (f a) (f b)), σ4.ptrs, σ4.mem⟩ := by
      cases o <;> simp [BOp.instr, BOp.eval, hr1, hr2]
    have h5' : RegBound okR okP ⟨update σ4.regs r1 (o.eval (f a) (f b)), σ4.ptrs, σ4.mem⟩ :=
      h4.setReg hR
    have e5 : Exec (RegBound okR okP) (op (o.instr r1 r2)) σ4
        ⟨update σ4.regs r1 (o.eval (f a) (f b)), σ4.ptrs, σ4.mem⟩ 1 := by
      have : Exec (RegBound okR okP) (op (o.instr r1 r2)) σ4 (opEff (o.instr r1 r2) σ4) 1 := by
        refine exec_op (by cases o <;> trivial) h4 (by rw [hval]; exact h5') ?_
        cases o <;> simp [BOp.instr, DivOK, hr2]
        exact hD d a b rfl
      rwa [hval] at this
    set σ5 : St := ⟨update σ4.regs r1 (o.eval (f a) (f b)), σ4.ptrs, σ4.mem⟩
    have e6 := exec_op' (G := RegBound okR okP) (σ := σ5) (isStraight_pset q (ad d))
      (by intros; simp) h5' (h5'.setPtr hPd)
    set σ6 := opEff (.pset q (ad d)) σ5
    have h6 : RegBound okR okP σ6 := e6.finish
    have e7 := exec_op' (G := RegBound okR okP) (σ := σ6) (isStraight_store q r1)
      (by intros; simp) h6 (h6.setMem (h6.1 r1))
    refine ⟨_, Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_cons e4
      (Exec.seqs_cons e5 (Exec.seqs_cons e6 (Exec.seqs_cons e7 (Exec.seqs_nil e7.finish))))))),
      ?_, ?_, ?_, ?_⟩
    · intro c'
      simp only [σ6, σ5, opEff_store, opEff_pset, update_self, MI.step, MI.dst, MI.val, hm4]
      by_cases hc : c' = d
      · subst hc; simp
      · rw [update_of_ne (hinj.ne hc), update_of_ne hc]; exact hf c'
    · intro x hx
      simp only [σ6, σ5, opEff_store, opEff_pset, update_self, hm4]
      rw [update_of_ne (hx d)]
    · intro r hr hr'
      simp [σ6, σ5, σ4, σ3, σ2, σ1, update_of_ne hr, update_of_ne hr']
    · intro p hp; simp [σ6, σ5, σ4, σ3, σ2, σ1, update_of_ne hp]

/-- Execution of compiled straight-line code. -/
theorem mcode_exec (ad : ℕ → ℤ) (hinj : Injective ad) {q r1 r2 : ℕ} (h12 : r1 ≠ r2)
    (L : List MI) {σ : St} {f : ℕ → ℝ} (hσ : RegBound okR okP σ) (hf : Rel ad σ f)
    (hok : MOK okR okP ad L f) :
    ∃ σ', Exec (RegBound okR okP) (mcode ad q r1 r2 L) σ σ' (mcost L) ∧ Rel ad σ' (mrun L f) ∧
      (∀ x, (∀ c, x ≠ ad c) → σ'.mem x = σ.mem x) ∧
      (∀ r, r ≠ r1 → r ≠ r2 → σ'.regs r = σ.regs r) ∧
      (∀ p, p ≠ q → σ'.ptrs p = σ.ptrs p) := by
  induction L generalizing σ f with
  | nil => exact ⟨σ, Exec.seqs_nil hσ, hf, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := hok
    obtain ⟨σ1, e1, hf1, hm1, hr1, hp1⟩ := MI_exec ad hinj h12 i hσ hf hi
    obtain ⟨σ2, e2, hf2, hm2, hr2, hp2⟩ := ih e1.finish hf1 hL
    refine ⟨σ2, Exec.seqs_cons e1 e2, hf2, fun x hx => (hm2 x hx).trans (hm1 x hx),
      fun r h h' => (hr2 r h h').trans (hr1 r h h'), fun p h => (hp2 p h).trans (hp1 p h)⟩

end exec

/-! ## Length bounds -/

theorem rationalLength_neg (q : ℚ) : rationalLength (-q) = rationalLength q := by
  simp [rationalLength]

theorem rationalLength_mul_le (a b : ℚ) :
    rationalLength (a * b) ≤ rationalLength a + rationalLength b := by
  have hD : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have h := rationalLength_le_of_mul_eq (a * b) (a.den * b.den) hD (a.num * b.num) (by
    push_cast
    nth_rewrite 1 [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp)
  have h1 := size_mul_le a.num.natAbs b.num.natAbs
  have h2 := size_mul_le a.den b.den
  rw [Int.natAbs_mul] at h
  unfold rationalLength at h ⊢
  omega

theorem rationalLength_add_le (a b : ℚ) :
    rationalLength (a + b) ≤ 2 * rationalLength a + 2 * rationalLength b := by
  have hD : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  have h := rationalLength_le_of_mul_eq (a + b) (a.den * b.den) hD
    (a.num * b.den + b.num * a.den) (by
    push_cast
    nth_rewrite 1 [← Rat.num_div_den a, ← Rat.num_div_den b]
    field_simp)
  have h0 : (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs ≤
      a.num.natAbs * b.den + b.num.natAbs * a.den := by
    have := Int.natAbs_add_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
    simpa [Int.natAbs_mul] using this
  have h1 := Nat.size_le_size h0
  have h2 := size_add_le (a.num.natAbs * b.den) (b.num.natAbs * a.den)
  have h3 := size_mul_le a.num.natAbs b.den
  have h4 := size_mul_le b.num.natAbs a.den
  have h5 := size_mul_le a.den b.den
  unfold rationalLength at h ⊢
  omega

theorem rationalLength_sub_le (a b : ℚ) :
    rationalLength (a - b) ≤ 2 * rationalLength a + 2 * rationalLength b := by
  rw [sub_eq_add_neg]
  have := rationalLength_add_le a (-b)
  rwa [rationalLength_neg] at this

theorem rationalLength_div_le (a b : ℚ) :
    rationalLength (a / b) ≤ rationalLength a + rationalLength b := by
  rw [div_eq_mul_inv]
  refine (rationalLength_mul_le a b⁻¹).trans ?_
  have : rationalLength b⁻¹ = rationalLength b := by
    unfold rationalLength
    by_cases hb : b.num = 0
    · have : b = 0 := Rat.num_eq_zero.1 hb
      subst this; simp
    · rw [Rat.num_inv, Rat.den_inv, if_neg hb, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb]
      simp only [Int.natAbs_natCast, one_mul]
      omega
  omega

/-- Cell contents are rationals of length `≤ X` on cells `< N`. -/
def LenOK (N X : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ c < N, ∃ q : ℚ, f c = (q : ℝ) ∧ rationalLength q ≤ X

/-- All constants have length `≤ Λ` and all source cells are `< N`. -/
def CodeOK (N Λ : ℕ) : List MI → Prop
  | [] => True
  | MI.cst _ c :: L => rationalLength c ≤ Λ ∧ CodeOK N Λ L
  | MI.bin _ _ a b :: L => a < N ∧ b < N ∧ CodeOK N Λ L

theorem CodeOK_append {N Λ : ℕ} (L₁ L₂ : List MI) :
    CodeOK N Λ (L₁ ++ L₂) ↔ CodeOK N Λ L₁ ∧ CodeOK N Λ L₂ := by
  induction L₁ with
  | nil => simp [CodeOK]
  | cons i L ih => cases i <;> simp [CodeOK, ih, and_assoc]

theorem CodeOK_mono {N N' Λ Λ' : ℕ} (hN : N ≤ N') (hΛ : Λ ≤ Λ') :
    ∀ L, CodeOK N Λ L → CodeOK N' Λ' L
  | [], _ => trivial
  | MI.cst _ _ :: L, ⟨h1, h2⟩ => ⟨h1.trans hΛ, CodeOK_mono hN hΛ L h2⟩
  | MI.bin _ _ _ _ :: L, ⟨h1, h2, h3⟩ => ⟨by omega, by omega, CodeOK_mono hN hΛ L h3⟩

theorem LenOK.mono {N X Y : ℕ} {f : ℕ → ℝ} (h : LenOK N X f) (hXY : X ≤ Y) : LenOK N Y f :=
  fun c hc => by obtain ⟨q, hq, hl⟩ := h c hc; exact ⟨q, hq, hl.trans hXY⟩

/-- One step: value written has length `≤ 4X` (if `Λ ≤ X`), and the invariant propagates. -/
theorem step_len {N X Λ : ℕ} (hΛ : Λ ≤ X) (i : MI) (L : List MI) (hc : CodeOK N Λ (i :: L))
    {f : ℕ → ℝ} (hf : LenOK N X f) :
    (∃ q : ℚ, i.val f = (q : ℝ) ∧ rationalLength q ≤ 4 * X) ∧ LenOK N (4 * X) (i.step f) := by
  have hval : ∃ q : ℚ, i.val f = (q : ℝ) ∧ rationalLength q ≤ 4 * X := by
    cases i with
    | cst d c => exact ⟨c, rfl, by have := hc.1; omega⟩
    | bin o d a b =>
      obtain ⟨ha, hb, -⟩ := hc
      obtain ⟨qa, hqa, hla⟩ := hf a ha
      obtain ⟨qb, hqb, hlb⟩ := hf b hb
      cases o with
      | add => exact ⟨qa + qb, by simp [MI.val, BOp.eval, hqa, hqb],
          (rationalLength_add_le qa qb).trans (by omega)⟩
      | sub => exact ⟨qa - qb, by simp [MI.val, BOp.eval, hqa, hqb],
          (rationalLength_sub_le qa qb).trans (by omega)⟩
      | mul => exact ⟨qa * qb, by simp [MI.val, BOp.eval, hqa, hqb],
          (rationalLength_mul_le qa qb).trans (by omega)⟩
      | div => exact ⟨qa / qb, by simp [MI.val, BOp.eval, hqa, hqb],
          (rationalLength_div_le qa qb).trans (by omega)⟩
  refine ⟨hval, fun c hcN => ?_⟩
  simp only [MI.step]
  by_cases hcd : c = i.dst
  · subst hcd; simpa using hval
  · rw [update_of_ne hcd]; exact (hf c hcN).elim fun q h => ⟨q, h.1, h.2.trans (by omega)⟩

/-- Written values along the run have length `≤ 4 ^ L.length * X`; gives `MOK` for any `okR`
containing short rationals. -/
theorem MOK_of_len {okR : ℝ → Prop} {okP : ℤ → Prop} (ad : ℕ → ℤ) {N Λ X : ℕ} (hΛ : Λ ≤ X)
    (L : List MI) (hc : CodeOK N Λ L) {f : ℕ → ℝ} (hf : LenOK N X f)
    (hR : ∀ q : ℚ, rationalLength q ≤ 4 ^ L.length * X → okR (q : ℝ))
    (hP : ∀ i ∈ L, ∀ c ∈ i.cells, okP (ad c))
    (hD : ∀ i ∈ L, ∀ d a b, i ≠ MI.bin .div d a b) :
    MOK okR okP ad L f := by
  induction L generalizing f X with
  | nil => trivial
  | cons i L ih =>
    obtain ⟨⟨q, hq, hl⟩, hf'⟩ := step_len hΛ i L hc hf
    refine ⟨⟨?_, hP i List.mem_cons_self, fun d a b h => absurd h (hD i List.mem_cons_self d a b)⟩,
      ?_⟩
    · rw [hq]; apply hR; simp only [List.length_cons, pow_succ]
      have : 4 * X ≤ 4 ^ L.length * 4 * X := by
        have := Nat.one_le_pow L.length 4 (by norm_num)
        nlinarith
      omega
    · have hc' : CodeOK N Λ L := by cases i <;> simp only [CodeOK] at hc <;> tauto
      refine ih (X := 4 * X) (by omega) hc' hf' (fun q hq => hR q ?_)
        (fun j hj => hP j (List.mem_cons_of_mem _ hj))
        (fun j hj => hD j (List.mem_cons_of_mem _ hj))
      simp only [List.length_cons, pow_succ]; nlinarith

/-- Final cell contents have length `≤ 4 ^ L.length * X`. -/
theorem mrun_len {N Λ X : ℕ} (hΛ : Λ ≤ X) (L : List MI) (hc : CodeOK N Λ L) {f : ℕ → ℝ}
    (hf : LenOK N X f) : LenOK N (4 ^ L.length * X) (mrun L f) := by
  induction L generalizing f X with
  | nil => simpa using hf
  | cons i L ih =>
    obtain ⟨-, hf'⟩ := step_len hΛ i L hc hf
    have hc' : CodeOK N Λ L := by cases i <;> simp only [CodeOK] at hc <;> tauto
    have := ih (X := 4 * X) (by omega) hc' hf'
    simp only [mrun_cons, List.length_cons, pow_succ]
    exact this.mono (by nlinarith)

end DetPermanentApprox.RAM.SL

end

-- ===== Sol_RAMNUM_exp =====
section

/-!
# EXPUP: truncated exponential series on the real RAM (worker RAMNUM)

`expUp u nR cnt jr term sum one res cs` computes, for `regs u = u` and `regs nR = N` (a natural
number), `regs res = cs · Σ_{j ≤ N} u^j / j!` by the recurrence `term_{j+1} = term_j · u / (j+1)`.
With `N = expDegree n s` and `cs = 1 + 2/2^(s+5)` this is `expUpper n s u` (`expUp_expUpper`).
Cost `≤ 7N + 9`; every written value is a rational of length `≤ expBound N u cs`.
-/

namespace DetPermanentApprox.RAM.Num

open Function DetPermanentApprox.RAM DetPermanentApprox.RAM.SL Stmt
open DetPermanentApprox.Main (rationalLength)

/-- `j`-th term `u^j / j!`. -/
noncomputable def expTerm (u : ℚ) (j : ℕ) : ℚ := u ^ j / (j.factorial : ℚ)

/-- Partial sum `Σ_{j ≤ k} u^j / j!`. -/
noncomputable def expSum (u : ℚ) (k : ℕ) : ℚ := ∑ j ∈ Finset.range (k + 1), expTerm u j

/-- The program. Registers `u nR cnt jr term sum one res` must be pairwise distinct. -/
noncomputable def expUp (u nR cnt jr term sum one res : ℕ) (cs : ℚ) : Stmt :=
  seqs [op (.const one 1), op (.const term 1), op (.const sum 1), op (.const jr 0), copyReg cnt nR,
    whileGt cnt (seqs [op (.add jr jr one), op (.mul term term u), op (.div term term jr),
      op (.add sum sum term), op (.sub cnt cnt one)]),
    op (.const res (cs : ℝ)), op (.mul res res sum)]

/-! ## Length bounds -/

theorem size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; have := size_mul_le (a ^ k) a; rw [Nat.succ_mul]; omega

theorem size_factorial_le (k : ℕ) : k.factorial.size ≤ k * k.size + 1 :=
  (Nat.size_le_size (Nat.factorial_le_pow k)).trans (size_pow_le k k)

/-- The length bound for EXPUP (`= 2(N+1)(ℓ(u) + size N + 2) + ℓ(cs)`). -/
def expBound (N : ℕ) (u cs : ℚ) : ℕ :=
  2 * (N * rationalLength u) + 2 * (N * N.size) + 4 * N + 2 * rationalLength u + 2 * N.size + 4 +
    rationalLength cs

theorem size_num_le (u : ℚ) : u.num.natAbs.size ≤ rationalLength u := by
  unfold rationalLength; omega

theorem size_den_le (u : ℚ) : u.den.size ≤ rationalLength u := by
  unfold rationalLength; omega

theorem two_le_rl (u : ℚ) : 2 ≤ rationalLength u := by unfold rationalLength; omega

theorem expTerm_mul (u : ℚ) (k : ℕ) :
    expTerm u k * ((u.den ^ k * k.factorial : ℕ) : ℚ) = ((u.num ^ k : ℤ) : ℚ) := by
  unfold expTerm
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  push_cast
  rw [← Rat.mul_den_eq_num u, mul_pow]
  field_simp

theorem len_expTerm {N k : ℕ} (u cs : ℚ) (hk : k ≤ N) :
    rationalLength (expTerm u k) ≤ expBound N u cs := by
  have h := rationalLength_le_of_mul_eq (expTerm u k) (u.den ^ k * k.factorial)
    (Nat.mul_pos (pow_pos u.den_pos _) (Nat.factorial_pos k)) _ (expTerm_mul u k)
  have h1 : (u.num ^ k).natAbs.size ≤ k * rationalLength u + 1 := by
    rw [Int.natAbs_pow]
    exact (size_pow_le _ _).trans (by have := Nat.mul_le_mul_left k (size_num_le u); omega)
  have h2 : (u.den ^ k * k.factorial).size ≤ k * rationalLength u + N * N.size + 2 := by
    have := size_mul_le (u.den ^ k) k.factorial
    have := (size_pow_le u.den k).trans (by have := Nat.mul_le_mul_left k (size_den_le u); omega :
      k * u.den.size + 1 ≤ k * rationalLength u + 1)
    have := (size_factorial_le k).trans (by have := Nat.mul_le_mul hk (Nat.size_le_size hk); omega :
      k * k.size + 1 ≤ N * N.size + 1)
    omega
  have h3 : k * rationalLength u ≤ N * rationalLength u := Nat.mul_le_mul_right _ hk
  unfold expBound
  omega

/-- `u^{k+1}/k!` (the intermediate value `term · u`). -/
theorem len_expMid {N k : ℕ} (u cs : ℚ) (hk : k < N) :
    rationalLength (expTerm u k * u) ≤ expBound N u cs := by
  have he : expTerm u k * u * ((u.den ^ (k + 1) * k.factorial : ℕ) : ℚ) = ((u.num ^ (k + 1) : ℤ) : ℚ) := by
    unfold expTerm
    have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    rw [← Rat.mul_den_eq_num u, mul_pow]
    field_simp
    ring
  have h := rationalLength_le_of_mul_eq _ (u.den ^ (k + 1) * k.factorial)
    (Nat.mul_pos (pow_pos u.den_pos _) (Nat.factorial_pos k)) _ he
  have h1 : (u.num ^ (k + 1)).natAbs.size ≤ (k + 1) * rationalLength u + 1 := by
    rw [Int.natAbs_pow]
    exact (size_pow_le _ _).trans (by have := Nat.mul_le_mul_left (k + 1) (size_num_le u); omega)
  have h2 : (u.den ^ (k + 1) * k.factorial).size ≤ (k + 1) * rationalLength u + N * N.size + 2 := by
    have := size_mul_le (u.den ^ (k + 1)) k.factorial
    have := (size_pow_le u.den (k + 1)).trans (by
      have := Nat.mul_le_mul_left (k + 1) (size_den_le u); omega :
      (k + 1) * u.den.size + 1 ≤ (k + 1) * rationalLength u + 1)
    have := (size_factorial_le k).trans (by
      have := Nat.mul_le_mul hk.le (Nat.size_le_size hk.le); omega :
      k * k.size + 1 ≤ N * N.size + 1)
    omega
  have h3 : (k + 1) * rationalLength u ≤ N * rationalLength u := Nat.mul_le_mul_right _ hk
  unfold expBound
  omega

theorem expSum_mul (u : ℚ) (k : ℕ) :
    ∃ A : ℤ, expSum u k * ((u.den ^ k * k.factorial : ℕ) : ℚ) = A ∧
      A.natAbs ≤ (k + 1) * (max u.num.natAbs u.den) ^ k * k.factorial := by
  set Mx := max u.num.natAbs u.den
  induction k with
  | zero => exact ⟨1, by simp [expSum, expTerm], by simp⟩
  | succ k ih =>
    obtain ⟨A, hA, hAb⟩ := ih
    refine ⟨A * u.den * (k + 1) + u.num ^ (k + 1), ?_, ?_⟩
    · have hs : expSum u (k + 1) = expSum u k + expTerm u (k + 1) := by
        simp [expSum, Finset.sum_range_succ _ (k + 1)]
      rw [hs, add_mul]
      have ht := expTerm_mul u (k + 1)
      have : expSum u k * ((u.den ^ (k + 1) * (k + 1).factorial : ℕ) : ℚ) =
          expSum u k * ((u.den ^ k * k.factorial : ℕ) : ℚ) * (u.den * (k + 1)) := by
        push_cast; rw [Nat.factorial_succ]; push_cast; ring
      rw [this, hA, ht]; push_cast; ring
    · have hden : u.den ≤ Mx := le_max_right _ _
      have hnum : u.num.natAbs ≤ Mx := le_max_left _ _
      have hfac : 1 ≤ (k + 1).factorial := Nat.factorial_pos _
      calc (A * u.den * (k + 1) + u.num ^ (k + 1)).natAbs
          ≤ A.natAbs * u.den * (k + 1) + u.num.natAbs ^ (k + 1) := by
            have := Int.natAbs_add_le (A * u.den * (k + 1)) (u.num ^ (k + 1))
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
            have h' : ((k : ℤ) + 1).natAbs = k + 1 := by omega
            rw [h'] at this; exact this
        _ ≤ (k + 1) * Mx ^ k * k.factorial * Mx * (k + 1) + Mx ^ (k + 1) := by
            gcongr
        _ ≤ (k + 1 + 1) * Mx ^ (k + 1) * (k + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ]
            have : Mx ^ k * Mx ≤ Mx ^ k * Mx * (k + 1) * k.factorial :=
              le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
                (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
            nlinarith

theorem len_expSum {N k : ℕ} (u cs : ℚ) (hk : k ≤ N) :
    rationalLength (expSum u k) ≤ expBound N u cs := by
  obtain ⟨A, hA, hAb⟩ := expSum_mul u k
  have h := rationalLength_le_of_mul_eq (expSum u k) (u.den ^ k * k.factorial)
    (Nat.mul_pos (pow_pos u.den_pos _) (Nat.factorial_pos k)) _ hA
  set Mx := max u.num.natAbs u.den
  have hMx : Mx.size ≤ rationalLength u := by
    rcases le_total u.num.natAbs u.den with h' | h'
    · rw [show Mx = u.den from max_eq_right h']; exact size_den_le u
    · rw [show Mx = u.num.natAbs from max_eq_left h']; exact size_num_le u
  have hkN : k * rationalLength u ≤ N * rationalLength u := Nat.mul_le_mul_right _ hk
  have hfac : k.factorial.size ≤ N * N.size + 1 :=
    (size_factorial_le k).trans (by have := Nat.mul_le_mul hk (Nat.size_le_size hk); omega)
  have h1 : A.natAbs.size ≤ N.size + N * rationalLength u + N * N.size + 5 := by
    refine (Nat.size_le_size hAb).trans ?_
    have := size_mul_le ((k + 1) * Mx ^ k) k.factorial
    have := size_mul_le (k + 1) (Mx ^ k)
    have := (size_pow_le Mx k).trans (by have := Nat.mul_le_mul_left k hMx; omega :
      k * Mx.size + 1 ≤ k * rationalLength u + 1)
    have := (Nat.size_le_size (show k + 1 ≤ N + 1 by omega)).trans (size_add_le N 1)
    have : (1 : ℕ).size = 1 := by decide
    omega
  have h2 : (u.den ^ k * k.factorial).size ≤ N * rationalLength u + N * N.size + 2 := by
    have := size_mul_le (u.den ^ k) k.factorial
    have := (size_pow_le u.den k).trans (by have := Nat.mul_le_mul_left k (size_den_le u); omega :
      k * u.den.size + 1 ≤ k * rationalLength u + 1)
    omega
  have := two_le_rl u
  unfold expBound
  omega

theorem len_nat_le {N k : ℕ} (u cs : ℚ) (hk : k ≤ N) :
    rationalLength (k : ℚ) ≤ expBound N u cs := by
  rw [rationalLength_natCast]
  have := Nat.size_le_size hk
  unfold expBound; omega

theorem len_final (N : ℕ) (u cs : ℚ) :
    rationalLength (cs * expSum u N) ≤ 2 * expBound N u cs := by
  have := rationalLength_mul_le cs (expSum u N)
  have := len_expSum (N := N) u cs le_rfl
  unfold expBound at *; omega

theorem len_small (N : ℕ) (u cs : ℚ) : 2 ≤ expBound N u cs := by
  unfold expBound; omega

/-! ## Execution -/

section exec
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

/-- Generic state of the loop. -/
def mkSt (σ : St) (cnt jr term sum one : ℕ) (c j t s : ℝ) : St :=
  ⟨fun r => if r = cnt then c else if r = jr then j else if r = term then t else
    if r = sum then s else if r = one then 1 else σ.regs r, σ.ptrs, σ.mem⟩

section mk
variable (σ : St) {cnt jr term sum one : ℕ} (c j t s v : ℝ)

theorem mkSt_regs (r : ℕ) : (mkSt σ cnt jr term sum one c j t s).regs r =
    if r = cnt then c else if r = jr then j else if r = term then t else
      if r = sum then s else if r = one then 1 else σ.regs r := rfl

theorem mkSt_upd_cnt :
    update (mkSt σ cnt jr term sum one c j t s).regs cnt v =
      (mkSt σ cnt jr term sum one v j t s).regs := by
  funext r; by_cases hr : r = cnt
  · subst hr; simp [mkSt_regs]
  · simp [mkSt_regs, hr]

theorem mkSt_upd_jr (h1 : jr ≠ cnt) :
    update (mkSt σ cnt jr term sum one c j t s).regs jr v =
      (mkSt σ cnt jr term sum one c v t s).regs := by
  funext r; by_cases hr : r = jr
  · subst hr; simp [mkSt_regs, h1]
  · simp [mkSt_regs, hr]

theorem mkSt_upd_term (h1 : term ≠ cnt) (h2 : term ≠ jr) :
    update (mkSt σ cnt jr term sum one c j t s).regs term v =
      (mkSt σ cnt jr term sum one c j v s).regs := by
  funext r; by_cases hr : r = term
  · subst hr; simp [mkSt_regs, h1, h2]
  · simp [mkSt_regs, hr]

theorem mkSt_upd_sum (h1 : sum ≠ cnt) (h2 : sum ≠ jr) (h3 : sum ≠ term) :
    update (mkSt σ cnt jr term sum one c j t s).regs sum v =
      (mkSt σ cnt jr term sum one c j t v).regs := by
  funext r; by_cases hr : r = sum
  · subst hr; simp [mkSt_regs, h1, h2, h3]
  · simp [mkSt_regs, hr]

end mk

/-- **EXPUP.** -/
theorem expUp_exec {u nR cnt jr term sum one res : ℕ}
    (hd : [u, nR, cnt, jr, term, sum, one, res].Nodup) (cs : ℚ) {σ : St} (uq : ℚ) (N : ℕ)
    (hu : σ.regs u = uq) (hN : σ.regs nR = N) (hσ : RegBound okR okP σ)
    (hR : ∀ x : ℚ, rationalLength x ≤ 2 * expBound N uq cs → okR x) :
    ∃ σ' t, Exec (RegBound okR okP) (expUp u nR cnt jr term sum one res cs) σ σ' t ∧
      t ≤ 7 * N + 9 ∧ σ'.regs res = ((cs * expSum uq N : ℚ) : ℝ) ∧
      rationalLength (cs * expSum uq N) ≤ 2 * expBound N uq cs ∧
      σ'.mem = σ.mem ∧ σ'.ptrs = σ.ptrs ∧
      (∀ r, r ≠ cnt → r ≠ jr → r ≠ term → r ≠ sum → r ≠ one → r ≠ res → σ'.regs r = σ.regs r) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h12, h13, h14, h15, h16, h17, h18⟩, ⟨h23, h24, h25, h26, h27, h28⟩,
    ⟨h34, h35, h36, h37, h38⟩, ⟨h45, h46, h47, h48⟩, ⟨h56, h57, h58⟩, ⟨h67, h68⟩, h78, -⟩ := hd
  have hB : ∀ x : ℚ, rationalLength x ≤ expBound N uq cs → okR x := fun x hx =>
    hR x (by omega)
  have hsm := len_small N uq cs
  have ok0 : okR 0 := by simpa using hB 0 (by rw [rationalLength_zero]; exact hsm)
  have ok1 : okR 1 := by simpa using hB 1 (by rw [rationalLength_one]; exact hsm)
  have okn : ∀ k ≤ N, okR (k : ℝ) := fun k hk => by exact_mod_cast hB k (len_nat_le uq cs hk)
  set mk := mkSt σ cnt jr term sum one
  have mk_ok : ∀ c j t s, okR c → okR j → okR t → okR s → RegBound okR okP (mk c j t s) := by
    intro c j t s hc hj ht hs
    refine ⟨fun r => ?_, hσ.2.1, hσ.2.2⟩
    simp only [mk, mkSt]; split_ifs <;> first | assumption | exact hσ.1 r
  -- effects of the body instructions on generic states
  have rd : ∀ c j t s, (mk c j t s).regs cnt = c ∧ (mk c j t s).regs jr = j ∧
      (mk c j t s).regs term = t ∧ (mk c j t s).regs sum = s ∧ (mk c j t s).regs one = 1 ∧
      (mk c j t s).regs u = uq := by
    intro c j t s
    simp only [mk, mkSt_regs]
    simp [Ne.symm h34, Ne.symm h35, Ne.symm h45, Ne.symm h36, Ne.symm h46, Ne.symm h56,
      Ne.symm h37, Ne.symm h47, Ne.symm h57, Ne.symm h67, h13, h14, h15, h16, h17, hu]
  have eA : ∀ c j t s, opEff (.add jr jr one) (mk c j t s) = mk c (j + 1) t s := by
    intro c j t s
    rw [opEff_add, (rd c j t s).2.1, (rd c j t s).2.2.2.2.1]
    exact St.ext (mkSt_upd_jr σ c j t s _ (Ne.symm h34)) rfl rfl
  have eM : ∀ c j t s, opEff (.mul term term u) (mk c j t s) = mk c j (t * uq) s := by
    intro c j t s
    rw [opEff_mul, (rd c j t s).2.2.1, (rd c j t s).2.2.2.2.2]
    exact St.ext (mkSt_upd_term σ c j t s _ (Ne.symm h35) (Ne.symm h45)) rfl rfl
  have eD : ∀ c j t s, opEff (.div term term jr) (mk c j t s) = mk c j (t / j) s := by
    intro c j t s
    rw [opEff_div, (rd c j t s).2.2.1, (rd c j t s).2.1]
    exact St.ext (mkSt_upd_term σ c j t s _ (Ne.symm h35) (Ne.symm h45)) rfl rfl
  have eS : ∀ c j t s, opEff (.add sum sum term) (mk c j t s) = mk c j t (s + t) := by
    intro c j t s
    rw [opEff_add, (rd c j t s).2.2.2.1, (rd c j t s).2.2.1]
    exact St.ext (mkSt_upd_sum σ c j t s _ (Ne.symm h36) (Ne.symm h46) (Ne.symm h56)) rfl rfl
  have eC : ∀ c j t s, opEff (.sub cnt cnt one) (mk c j t s) = mk (c - 1) j t s := by
    intro c j t s
    rw [opEff_sub, (rd c j t s).1, (rd c j t s).2.2.2.2.1]
    exact St.ext (mkSt_upd_cnt σ c j t s _) rfl rfl
  have hjr : ∀ c j t s, (mk c j t s).regs jr = j := fun c j t s => (rd c j t s).2.1
  have hcnt : ∀ c j t s, (mk c j t s).regs cnt = c := fun c j t s => (rd c j t s).1
  -- prefix
  have e1 := exec_op' (G := RegBound okR okP) (σ := σ) (isStraight_const one 1)
    (by intros; simp) hσ (by simpa using hσ.setReg ok1)
  set σ1 := opEff (.const one 1) σ
  have e2 := exec_op' (G := RegBound okR okP) (σ := σ1) (isStraight_const term 1)
    (by intros; simp) e1.finish (by simpa using e1.finish.setReg ok1)
  set σ2 := opEff (.const term 1) σ1
  have e3 := exec_op' (G := RegBound okR okP) (σ := σ2) (isStraight_const sum 1)
    (by intros; simp) e2.finish (by simpa using e2.finish.setReg ok1)
  set σ3 := opEff (.const sum 1) σ2
  have e4 := exec_op' (G := RegBound okR okP) (σ := σ3) (isStraight_const jr 0)
    (by intros; simp) e3.finish (by simpa using e3.finish.setReg ok0)
  set σ4 := opEff (.const jr 0) σ3
  have hN4 : σ4.regs nR = N := by
    simp only [σ4, σ3, σ2, σ1, opEff_const]
    rw [update_of_ne h24, update_of_ne h26, update_of_ne h25, update_of_ne h27, hN]
  have e5 := copyReg_spec (d := cnt) (s := nR) (Ne.symm h23) e4.finish ok0
  have hst5 : (⟨update σ4.regs cnt (σ4.regs nR), σ4.ptrs, σ4.mem⟩ : St) =
      mk (((N - 0 : ℕ) : ℝ)) ((0 : ℕ) : ℝ) (expTerm uq 0 : ℝ) (expSum uq 0 : ℝ) := by
    rw [hN4]
    refine St.ext (funext fun r => ?_) rfl rfl
    simp only [mk, mkSt_regs, σ4, σ3, σ2, σ1, opEff_const]
    simp only [expTerm, expSum, Nat.sub_zero, Nat.cast_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, Rat.cast_one]
    by_cases r1 : r = cnt
    · simp [r1]
    by_cases r2 : r = jr
    · simp [r1, r2, h12, h13, h14, h15, h16, h17, h18, h23, h24, h25, h26, h27, h28, h34, h35, h36, h37, h38, h45, h46, h47, h48, h56, h57, h58, h67, h68, h78, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h17, Ne.symm h18, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h37, Ne.symm h38, Ne.symm h45, Ne.symm h46, Ne.symm h47, Ne.symm h48, Ne.symm h56, Ne.symm h57, Ne.symm h58, Ne.symm h67, Ne.symm h68, Ne.symm h78]
    by_cases r3 : r = term
    · simp [r1, r2, r3, h12, h13, h14, h15, h16, h17, h18, h23, h24, h25, h26, h27, h28, h34, h35, h36, h37, h38, h45, h46, h47, h48, h56, h57, h58, h67, h68, h78, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h17, Ne.symm h18, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h37, Ne.symm h38, Ne.symm h45, Ne.symm h46, Ne.symm h47, Ne.symm h48, Ne.symm h56, Ne.symm h57, Ne.symm h58, Ne.symm h67, Ne.symm h68, Ne.symm h78]
    by_cases r4 : r = sum
    · simp [r1, r2, r3, r4, h12, h13, h14, h15, h16, h17, h18, h23, h24, h25, h26, h27, h28, h34, h35, h36, h37, h38, h45, h46, h47, h48, h56, h57, h58, h67, h68, h78, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h17, Ne.symm h18, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h37, Ne.symm h38, Ne.symm h45, Ne.symm h46, Ne.symm h47, Ne.symm h48, Ne.symm h56, Ne.symm h57, Ne.symm h58, Ne.symm h67, Ne.symm h68, Ne.symm h78]
    by_cases r5 : r = one
    · simp [r1, r2, r3, r4, r5, h12, h13, h14, h15, h16, h17, h18, h23, h24, h25, h26, h27, h28, h34, h35, h36, h37, h38, h45, h46, h47, h48, h56, h57, h58, h67, h68, h78, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, Ne.symm h16, Ne.symm h17, Ne.symm h18, Ne.symm h23, Ne.symm h24, Ne.symm h25, Ne.symm h26, Ne.symm h27, Ne.symm h28, Ne.symm h34, Ne.symm h35, Ne.symm h36, Ne.symm h37, Ne.symm h38, Ne.symm h45, Ne.symm h46, Ne.symm h47, Ne.symm h48, Ne.symm h56, Ne.symm h57, Ne.symm h58, Ne.symm h67, Ne.symm h68, Ne.symm h78]
    simp [r1, r2, r3, r4, r5]
  rw [hst5] at e5
  -- loop
  have hT : ∀ i : ℕ, ((expTerm uq (i + 1) : ℚ) : ℝ) =
      (expTerm uq i : ℝ) * uq / (((i + 1 : ℕ) : ℝ)) := by
    intro i
    simp only [expTerm, Nat.factorial_succ]; push_cast
    have : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
    field_simp; ring
  have hS : ∀ i : ℕ, ((expSum uq (i + 1) : ℚ) : ℝ) = (expSum uq i : ℝ) + (expTerm uq (i + 1) : ℝ) := by
    intro i; simp [expSum, Finset.sum_range_succ _ (i + 1)]
  let I : ℕ → St → Prop := fun i x => i ≤ N ∧
    x = mk (((N - i : ℕ) : ℝ)) ((i : ℕ) : ℝ) (expTerm uq i : ℝ) (expSum uq i : ℝ)
  have hloop := whileGt_count (G := RegBound okR okP) (r := cnt)
    (body := seqs [op (.add jr jr one), op (.mul term term u), op (.div term term jr),
      op (.add sum sum term), op (.sub cnt cnt one)]) N 5 I
    (by
      rintro i hi x ⟨-, rfl⟩
      refine ⟨by rw [hcnt]; push Not; exact_mod_cast (by omega : 0 < N - i), ?_⟩
      have okc : okR ((N - i : ℕ) : ℝ) := okn _ (by omega)
      have oki : okR ((i : ℕ) : ℝ) := okn _ (by omega)
      have oki1 : okR ((i : ℝ) + 1) := by exact_mod_cast okn (i + 1) (by omega)
      have okt : okR (expTerm uq i : ℝ) := hB _ (len_expTerm uq cs (by omega))
      have oktu : okR ((expTerm uq i : ℝ) * uq) := by
        exact_mod_cast hB _ (len_expMid uq cs hi)
      have okt1 : okR (expTerm uq (i + 1) : ℝ) := hB _ (len_expTerm uq cs (by omega))
      have oks : okR (expSum uq i : ℝ) := hB _ (len_expSum uq cs (by omega))
      have oks1 : okR (expSum uq (i + 1) : ℝ) := hB _ (len_expSum uq cs (by omega))
      have okc1 : okR ((N - (i + 1) : ℕ) : ℝ) := okn _ (by omega)
      set c : ℝ := ((N - i : ℕ) : ℝ)
      set T : ℝ := (expTerm uq i : ℝ)
      set S : ℝ := (expSum uq i : ℝ)
      have b1 := exec_op' (G := RegBound okR okP) (σ := mk c (i : ℝ) T S) (isStraight_add jr jr one)
        (by intros; simp) (mk_ok _ _ _ _ okc oki okt oks)
        (by rw [eA]; exact mk_ok _ _ _ _ okc oki1 okt oks)
      rw [eA] at b1
      have b2 := exec_op' (G := RegBound okR okP) (σ := mk c ((i : ℝ) + 1) T S)
        (isStraight_mul term term u) (by intros; simp) b1.finish
        (by rw [eM]; exact mk_ok _ _ _ _ okc oki1 oktu oks)
      rw [eM] at b2
      have hT' : T * uq / ((i : ℝ) + 1) = (expTerm uq (i + 1) : ℝ) := by
        rw [hT]; push_cast; ring
      have b3 := exec_op (G := RegBound okR okP) (σ := mk c ((i : ℝ) + 1) (T * uq) S)
        (isStraight_div term term jr) b2.finish
        (by rw [eD, hT']; exact mk_ok _ _ _ _ okc oki1 okt1 oks)
        (by simp only [DivOK, hjr]; positivity)
      rw [eD, hT'] at b3
      have b4 := exec_op' (G := RegBound okR okP) (σ := mk c ((i : ℝ) + 1) (expTerm uq (i + 1)) S)
        (isStraight_add sum sum term) (by intros; simp) b3.finish
        (by rw [eS, ← hS]; exact mk_ok _ _ _ _ okc oki1 okt1 oks1)
      rw [eS, ← hS] at b4
      have hc1 : c - 1 = ((N - (i + 1) : ℕ) : ℝ) := by
        simp only [c]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have b5 := exec_op' (G := RegBound okR okP)
        (σ := mk c ((i : ℝ) + 1) (expTerm uq (i + 1)) (expSum uq (i + 1)))
        (isStraight_sub cnt cnt one) (by intros; simp) b4.finish
        (by rw [eC, hc1]; exact mk_ok _ _ _ _ okc1 oki1 okt1 oks1)
      rw [eC, hc1] at b5
      refine ⟨_, _, Exec.seqs_cons b1 (Exec.seqs_cons b2 (Exec.seqs_cons b3 (Exec.seqs_cons b4
        (Exec.seqs_cons b5 (Exec.seqs_nil b5.finish))))), ⟨by omega, by push_cast; rfl⟩, by omega⟩)
    (by
      rintro x ⟨-, rfl⟩
      refine ⟨by rw [hcnt]; simp, mk_ok _ _ _ _ (okn _ (by omega)) (okn _ le_rfl)
        (hB _ (len_expTerm uq cs le_rfl)) (hB _ (len_expSum uq cs le_rfl))⟩)
    _ ⟨Nat.zero_le _, rfl⟩
  obtain ⟨y, t, hw, ⟨-, rfl⟩, ht⟩ := hloop
  -- suffix
  set y := mk (((N - N : ℕ) : ℝ)) ((N : ℕ) : ℝ) (expTerm uq N : ℝ) (expSum uq N : ℝ)
  have hyok : RegBound okR okP y := hw.finish
  have okcs : okR (cs : ℝ) := hB cs (by unfold expBound; omega)
  have e7 := exec_op' (G := RegBound okR okP) (σ := y) (isStraight_const res (cs : ℝ))
    (by intros; simp) hyok (by simpa using hyok.setReg okcs)
  set y1 := opEff (.const res (cs : ℝ)) y
  have hy1 : y1.regs sum = (expSum uq N : ℝ) := by
    simp [y1, y, mk, mkSt, h68, Ne.symm h36, Ne.symm h46, Ne.symm h56]
  have hy1r : y1.regs res = (cs : ℝ) := by simp [y1]
  have hfin : ((cs * expSum uq N : ℚ) : ℝ) = y1.regs res * y1.regs sum := by
    rw [hy1, hy1r]; push_cast; ring
  have e8 := exec_op' (G := RegBound okR okP) (σ := y1) (isStraight_mul res res sum)
    (by intros; simp) e7.finish (by
      simp only [opEff_mul]; rw [← hfin]; exact e7.finish.setReg (hR _ (len_final N uq cs)))
  refine ⟨_, _, Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_cons e4
    (Exec.seqs_cons e5 (Exec.seqs_cons hw (Exec.seqs_cons e7 (Exec.seqs_cons e8
    (Exec.seqs_nil e8.finish)))))))), by omega, ?_, len_final N uq cs, rfl, rfl, ?_⟩
  · simp only [opEff_mul, update_self]; rw [← hfin]
  · intro r hc hj ht' hs ho hr
    simp [y1, y, mk, mkSt, hc, hj, ht', hs, ho, hr]

end exec

/-- The EXPUP output with `N = expDegree n s`, `cs = 1 + 2/2^(s+5)` is `expUpper n s u`. -/
theorem expUp_expUpper (n s : ℕ) (u : ℚ) :
    (1 + 2 / 2 ^ (s + 5) : ℚ) * expSum u (DetPermanentApprox.Alg.expDegree n s) =
      DetPermanentApprox.Alg.expUpper n s u := by
  simp only [DetPermanentApprox.Alg.expUpper, expSum, expTerm]; ring

end DetPermanentApprox.RAM.Num

end

-- ===== Sol_RAMNUM_dot =====
section

/-!
# Dot-product blocks of straight-line code (worker RAMNUM)

`dot d t T` computes `cell d := Σ_{(c,a,b) ∈ T} c · cell a · cell b` using the scratch cell `t`.
-/

namespace DetPermanentApprox.RAM.SL

open Function
open DetPermanentApprox.Main (rationalLength)

/-- One term `t := c; t := t·a; t := t·b; d := d + t`. -/
def term (d t : ℕ) (x : ℚ × ℕ × ℕ) : List MI :=
  [MI.cst t x.1, MI.bin .mul t t x.2.1, MI.bin .mul t t x.2.2, MI.bin .add d d t]

/-- `d := Σ c · a · b`. -/
def dot (d t : ℕ) (T : List (ℚ × ℕ × ℕ)) : List MI := MI.cst d 0 :: T.flatMap (term d t)

/-- Value of a dot product. -/
noncomputable def dotVal (f : ℕ → ℝ) (T : List (ℚ × ℕ × ℕ)) : ℝ :=
  (T.map fun x => (x.1 : ℝ) * f x.2.1 * f x.2.2).sum

theorem dotVal_congr {f g : ℕ → ℝ} (T : List (ℚ × ℕ × ℕ))
    (h : ∀ x ∈ T, f x.2.1 = g x.2.1 ∧ f x.2.2 = g x.2.2) : dotVal f T = dotVal g T := by
  unfold dotVal; congr 1
  exact List.map_congr_left fun x hx => by rw [(h x hx).1, (h x hx).2]

theorem dotVal_cons (f : ℕ → ℝ) (x : ℚ × ℕ × ℕ) (T : List (ℚ × ℕ × ℕ)) :
    dotVal f (x :: T) = (x.1 : ℝ) * f x.2.1 * f x.2.2 + dotVal f T := by
  simp [dotVal]

theorem dotVal_append (f : ℕ → ℝ) (T₁ T₂ : List (ℚ × ℕ × ℕ)) :
    dotVal f (T₁ ++ T₂) = dotVal f T₁ + dotVal f T₂ := by
  simp [dotVal]

theorem dotVal_range (f : ℕ → ℝ) (l : ℕ) (g : ℕ → ℚ × ℕ × ℕ) :
    dotVal f ((List.range l).map g) = ∑ j ∈ Finset.range l, ((g j).1 : ℝ) * f (g j).2.1 * f (g j).2.2 := by
  induction l with
  | zero => simp [dotVal]
  | succ l ih =>
    rw [List.range_succ, List.map_append, dotVal_append, ih, Finset.sum_range_succ]
    simp [dotVal]

theorem dst_term {d t : ℕ} {x : ℚ × ℕ × ℕ} : ∀ i ∈ term d t x, i.dst = d ∨ i.dst = t := by
  intro i hi; simp [term] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [MI.dst]

theorem dst_dot {d t : ℕ} {T : List (ℚ × ℕ × ℕ)} : ∀ i ∈ dot d t T, i.dst = d ∨ i.dst = t := by
  intro i hi
  simp only [dot, List.mem_cons, List.mem_flatMap] at hi
  rcases hi with rfl | ⟨x, -, hx⟩
  · simp [MI.dst]
  · exact dst_term i hx

/-- Cells other than `d, t` are untouched by a dot block. -/
theorem dot_frame {d t : ℕ} (T : List (ℚ × ℕ × ℕ)) (f : ℕ → ℝ) (c : ℕ) (hd : c ≠ d)
    (ht : c ≠ t) : mrun (dot d t T) f c = f c :=
  mrun_of_not_dst _ f c fun i hi => by
    rcases dst_dot i hi with h | h <;> rw [h] <;> [exact hd.symm; exact ht.symm]

theorem terms_run {d t : ℕ} (hdt : d ≠ t) (T : List (ℚ × ℕ × ℕ))
    (hT : ∀ x ∈ T, x.2.1 ≠ d ∧ x.2.1 ≠ t ∧ x.2.2 ≠ d ∧ x.2.2 ≠ t) (f : ℕ → ℝ) :
    mrun (T.flatMap (term d t)) f d = f d + dotVal f T := by
  induction T generalizing f with
  | nil => simp [dotVal]
  | cons x T ih =>
    obtain ⟨ha1, ha2, hb1, hb2⟩ := hT x List.mem_cons_self
    rw [List.flatMap_cons, mrun_append]
    set g := mrun (term d t x) f with hg
    have hgd : g d = f d + (x.1 : ℝ) * f x.2.1 * f x.2.2 := by
      simp [g, term, MI.step, MI.dst, MI.val, BOp.eval, update_of_ne hdt, update_of_ne ha2,
        update_of_ne hb2]
    have hgo : ∀ c, c ≠ d → c ≠ t → g c = f c := fun c h1 h2 =>
      mrun_of_not_dst _ f c fun i hi => by
        rcases dst_term i hi with h | h <;> rw [h] <;> [exact h1.symm; exact h2.symm]
    rw [ih (fun y hy => hT y (List.mem_cons_of_mem _ hy)) g, hgd, dotVal_cons,
      dotVal_congr (g := f) T (fun y hy => by
        obtain ⟨h1, h2, h3, h4⟩ := hT y (List.mem_cons_of_mem _ hy)
        exact ⟨hgo _ h1 h2, hgo _ h3 h4⟩)]
    ring

/-- Main dot-block lemma. -/
theorem dot_run {d t : ℕ} (hdt : d ≠ t) (T : List (ℚ × ℕ × ℕ))
    (hT : ∀ x ∈ T, x.2.1 ≠ d ∧ x.2.1 ≠ t ∧ x.2.2 ≠ d ∧ x.2.2 ≠ t) (f : ℕ → ℝ) :
    mrun (dot d t T) f d = dotVal f T := by
  simp only [dot, mrun_cons]
  rw [terms_run hdt T hT]
  simp only [MI.step, MI.dst, MI.val, update_self, Rat.cast_zero, zero_add]
  exact dotVal_congr T fun x hx => by
    obtain ⟨h1, -, h3, -⟩ := hT x hx
    simp [update_of_ne h1, update_of_ne h3]

/-! ## Well-formedness: constants short, all cells `< N` -/

/-- Constants of length `≤ Λ`, sources `< N`, all cells `< N`, no divisions. -/
def Good (N Λ : ℕ) (L : List MI) : Prop :=
  CodeOK N Λ L ∧ (∀ i ∈ L, ∀ c ∈ i.cells, c < N) ∧ ∀ i ∈ L, ∀ d a b, i ≠ MI.bin .div d a b

theorem Good_append {N Λ : ℕ} {L₁ L₂ : List MI} (h₁ : Good N Λ L₁) (h₂ : Good N Λ L₂) :
    Good N Λ (L₁ ++ L₂) :=
  ⟨(CodeOK_append L₁ L₂).2 ⟨h₁.1, h₂.1⟩, fun i hi => by
    rcases List.mem_append.1 hi with h | h; exacts [h₁.2.1 i h, h₂.2.1 i h], fun i hi => by
    rcases List.mem_append.1 hi with h | h; exacts [h₁.2.2 i h, h₂.2.2 i h]⟩

theorem Good_nil {N Λ : ℕ} : Good N Λ [] := ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem Good_flatMap {N Λ : ℕ} {α : Type} (l : List α) (B : α → List MI)
    (h : ∀ a ∈ l, Good N Λ (B a)) : Good N Λ (l.flatMap B) := by
  induction l with
  | nil => exact Good_nil
  | cons a l ih =>
    rw [List.flatMap_cons]
    exact Good_append (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Good_cst {N Λ d : ℕ} {c : ℚ} (hd : d < N) (hc : rationalLength c ≤ Λ) :
    Good N Λ [MI.cst d c] :=
  ⟨⟨hc, trivial⟩, fun i hi => by simp at hi; subst hi; simpa [MI.cells] using hd,
    fun i hi => by simp at hi; subst hi; intro d a b h; cases h⟩

theorem Good_dot {N Λ d t : ℕ} {T : List (ℚ × ℕ × ℕ)} (hd : d < N) (ht : t < N)
    (h0 : 2 ≤ Λ) (hT : ∀ x ∈ T, rationalLength x.1 ≤ Λ ∧ x.2.1 < N ∧ x.2.2 < N) :
    Good N Λ (dot d t T) := by
  have : dot d t T = [MI.cst d 0] ++ T.flatMap (term d t) := rfl
  rw [this]
  refine Good_append (Good_cst hd (by rw [rationalLength_zero]; exact h0)) (Good_flatMap T _ fun x hx => ?_)
  obtain ⟨h1, h2, h3⟩ := hT x hx
  refine ⟨?_, ?_, ?_⟩
  · simp [term, CodeOK, h1, h2, h3, ht, hd]
  · intro i hi c hc
    simp [term] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [MI.cells] at hc <;> omega
  · intro i hi d' a b h
    simp [term] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> cases h

theorem length_dot (d t : ℕ) (T : List (ℚ × ℕ × ℕ)) : (dot d t T).length = 1 + 4 * T.length := by
  induction T with
  | nil => simp [dot]
  | cons x T ih => simp [dot, term] at ih ⊢; omega

theorem length_flatMap_le {α : Type} (l : List α) (B : α → List MI) (c : ℕ)
    (h : ∀ a ∈ l, (B a).length ≤ c) : (l.flatMap B).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

end DetPermanentApprox.RAM.SL

end

-- ===== Sol_RAMNUM_surfun =====
section

/-!
# Straight-line code for the numeric surrogate (worker RAMNUM): programs and cell semantics

Cells (natural numbers; tags mod 8 keep all families disjoint):
`one = 0, tmp = 1, out = 2, dout = 3, W = 4, DW = 5, acc = 6`,
`M j = 8+8j, S l = 9+8l, L j = 10+8j, DM j = 11+8j, DS l = 12+8l, DL j = 13+8j`.
All cells used are `< NN m = 8m + 24`.
-/

namespace DetPermanentApprox.RAM.Num

open Function DetPermanentApprox.RAM.SL DetPermanentApprox.Alg DetPermanentApprox.Main

def cOne : ℕ := 0
def cTmp : ℕ := 1
def cOut : ℕ := 2
def cDout : ℕ := 3
def cW : ℕ := 4
def cDW : ℕ := 5
def cAcc : ℕ := 6
def cM (j : ℕ) : ℕ := 8 + 8 * j
def cS (l : ℕ) : ℕ := 9 + 8 * l
def cL (j : ℕ) : ℕ := 10 + 8 * j
def cDM (j : ℕ) : ℕ := 11 + 8 * j
def cDS (l : ℕ) : ℕ := 12 + 8 * l
def cDL (j : ℕ) : ℕ := 13 + 8 * j
def NN (m : ℕ) : ℕ := 8 * m + 24


/-! ## Blocks -/

/-- `S l := Σ_{j<l} ρ^{j+1} C(l-1,j) · src(j+1)`. -/
noncomputable def sBlock (src dst : ℕ → ℕ) (K : ℚ) (l : ℕ) : List MI :=
  dot (dst l) cTmp ((List.range l).map fun j => (rho K ^ (j + 1) * ((l - 1).choose j : ℚ), src (j + 1), cOne))

noncomputable def sPart (src dst : ℕ → ℕ) (K : ℚ) (m : ℕ) : List MI :=
  (List.range m).flatMap fun l => sBlock src dst K (l + 1)

/-- `λ_l` (list index `l`). -/
def lamBlock (l : ℕ) : List MI :=
  dot cAcc cTmp ((List.range l).map fun j => (((j + 1 : ℕ) : ℚ), cL j, cS (l - j))) ++
    dot (cL l) cTmp [(1, cS (l + 1), cOne), (-(1 / ((l + 1 : ℕ) : ℚ)), cAcc, cOne)]

def lamPart (m : ℕ) : List MI := (List.range m).flatMap lamBlock

/-- Derivative of `λ_l`. -/
def dlamBlock (l : ℕ) : List MI :=
  dot cAcc cTmp ((List.range l).map (fun j => (((j + 1 : ℕ) : ℚ), cDL j, cS (l - j))) ++
      (List.range l).map (fun j => (((j + 1 : ℕ) : ℚ), cL j, cDS (l - j)))) ++
    dot (cDL l) cTmp [(1, cDS (l + 1), cOne), (-(1 / ((l + 1 : ℕ) : ℚ)), cAcc, cOne)]

def dlamPart (m : ℕ) : List MI := (List.range m).flatMap dlamBlock

noncomputable def outBlock (K : ℚ) (m : ℕ) (lc w o : ℕ → ℕ) : List MI :=
  dot (o 0) cTmp ((List.range m).map (fun j => (zstar K ^ (j + 1), lc j, cOne)) ++
    [(beta K m, w 0, cOne)])

/-- Value cells that are inputs of the value program. -/
def isInV (m c : ℕ) : Prop := c = cW ∨ ∃ j, 1 ≤ j ∧ j ≤ m ∧ c = cM j

/-- Input cells of the derivative program. -/
def isInD (m c : ℕ) : Prop := c = cDW ∨ ∃ j, 1 ≤ j ∧ j ≤ m ∧ (c = cM j ∨ c = cDM j)

noncomputable instance (m c : ℕ) : Decidable (isInV m c) := Classical.dec _

noncomputable instance (m c : ℕ) : Decidable (isInD m c) := Classical.dec _

/-- Zero all non-input cells `< NN m`. -/
def zeroPart (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : List MI :=
  ((List.range (NN m)).filter fun c => ¬ P c).map fun c => MI.cst c 0

noncomputable def core1 (K : ℚ) (m : ℕ) : List MI :=
  [MI.cst cOne 1] ++ sPart cM cS K m ++ lamPart m ++ outBlock K m cL (fun _ => cW) (fun _ => cOut)

noncomputable def core2 (K : ℚ) (m : ℕ) : List MI :=
  sPart cDM cDS K m ++ dlamPart m ++ outBlock K m cDL (fun _ => cDW) (fun _ => cDout)

/-- The value program. -/
noncomputable def valProg (K : ℚ) (m : ℕ) : List MI := zeroPart m (isInV m) ++ core1 K m

/-- The derivative program. -/
noncomputable def derProg (K : ℚ) (m : ℕ) : List MI := zeroPart m (isInD m) ++ (core1 K m ++ core2 K m)

/-! ## Facts about the numeric recurrences -/

theorem numericLambdas_length (S : ℕ → ℚ) (l : ℕ) : (numericLambdas S l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [numericLambdas, ih]

theorem numericDLambdas_length (S DS : ℕ → ℚ) (l : ℕ) : (numericDLambdas S DS l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [numericDLambdas, ih]

theorem numericLambdas_getD_succ (S : ℕ → ℚ) (l j : ℕ) (hj : j < l) :
    (numericLambdas S (l + 1)).getD j 0 = (numericLambdas S l).getD j 0 := by
  simp only [numericLambdas]
  rw [List.getD_append _ _ _ _ (by rw [numericLambdas_length]; exact hj)]

theorem numericLambdas_getD_last (S : ℕ → ℚ) (l : ℕ) :
    (numericLambdas S (l + 1)).getD l 0 = S (l + 1) - 1 / ((l + 1 : ℕ) : ℚ) *
      ∑ j ∈ Finset.range l, ((j + 1 : ℕ) : ℚ) * (numericLambdas S l).getD j 0 * S (l - j) := by
  simp only [numericLambdas]
  rw [List.getD_append_right _ _ _ _ (by rw [numericLambdas_length])]
  simp [numericLambdas_length]

theorem numericLambdas_getD_mono (S : ℕ → ℚ) (j l l' : ℕ) (hj : j < l) (hl : l ≤ l') :
    (numericLambdas S l').getD j 0 = (numericLambdas S l).getD j 0 := by
  induction l', hl using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [numericLambdas_getD_succ S k j (by omega), ih]

theorem numericDLambdas_getD_succ (S DS : ℕ → ℚ) (l j : ℕ) (hj : j < l) :
    (numericDLambdas S DS (l + 1)).getD j 0 = (numericDLambdas S DS l).getD j 0 := by
  simp only [numericDLambdas]
  rw [List.getD_append _ _ _ _ (by rw [numericDLambdas_length]; exact hj)]

theorem numericDLambdas_getD_last (S DS : ℕ → ℚ) (l : ℕ) :
    (numericDLambdas S DS (l + 1)).getD l 0 = DS (l + 1) - 1 / ((l + 1 : ℕ) : ℚ) *
      ∑ j ∈ Finset.range l, ((j + 1 : ℕ) : ℚ) *
        ((numericDLambdas S DS l).getD j 0 * S (l - j) + (numericLambdas S l).getD j 0 * DS (l - j)) := by
  simp only [numericDLambdas]
  rw [List.getD_append_right _ _ _ _ (by rw [numericDLambdas_length])]
  simp [numericDLambdas_length]

/-! ## Semantics of the parts -/

/-- Cells of the `S`-part. -/
theorem sPart_run (src dst : ℕ → ℕ) (K : ℚ) (m : ℕ) (M : ℕ → ℚ) (f : ℕ → ℝ)
    (hinj : Injective dst) (hds : ∀ l j, dst l ≠ src j) (hdo : ∀ l, dst l ≠ cOne)
    (hdt : ∀ l, dst l ≠ cTmp) (hst : ∀ j, src j ≠ cTmp) (hone : f cOne = 1)
    (hM : ∀ j, 1 ≤ j → j ≤ m → f (src j) = M j) :
    ∀ k ≤ m, (∀ l, 1 ≤ l → l ≤ k → mrun (sPart src dst K k) f (dst l) = numericS K M l) ∧
      (∀ c, (∀ l, c ≠ dst l) → c ≠ cTmp → mrun (sPart src dst K k) f c = f c) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun l h1 h2 => by omega, fun c _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set g := mrun (sPart src dst K k) f with hg
    have hsp : sPart src dst K (k + 1) = sPart src dst K k ++ sBlock src dst K (k + 1) := by
      simp [sPart, List.range_succ]
    rw [hsp]
    have hfr : ∀ c, c ≠ dst (k + 1) → c ≠ cTmp → mrun (sBlock src dst K (k + 1)) g c = g c :=
      fun c h1 h2 => dot_frame _ g c h1 h2
    refine ⟨fun l h1 h2 => ?_, fun c hc hct => ?_⟩
    · rw [mrun_append, ← hg]
      rcases Nat.lt_or_ge l (k + 1) with hl | hl
      · rw [hfr _ (fun h => by have := hinj h; omega) (hdt l)]; exact ih1 l h1 (by omega)
      · obtain rfl : l = k + 1 := by omega
        rw [sBlock, dot_run (hdt _) _ (by
          intro x hx
          simp only [List.mem_map, List.mem_range] at hx
          obtain ⟨j, -, rfl⟩ := hx
          exact ⟨(hds _ _).symm, hst _, (hdo _).symm, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩), dotVal_range]
        simp only [numericS, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ih2 _ (fun l => (hds l _).symm) (hst _), ih2 _ (fun l => (hdo l).symm)
          (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hM _ (by omega) (by omega), hone]
        push_cast; ring
    · rw [mrun_append, ← hg, hfr c (hc _) hct, ih2 c hc hct]

/-- Cells of the `λ`-part. -/
theorem lamPart_run (m : ℕ) (S : ℕ → ℚ) (f : ℕ → ℝ) (hone : f cOne = 1)
    (hS : ∀ l, 1 ≤ l → l ≤ m → f (cS l) = S l) :
    ∀ k ≤ m, (∀ j < k, mrun (lamPart k) f (cL j) = (numericLambdas S k).getD j 0) ∧
      (∀ c, (∀ j, c ≠ cL j) → c ≠ cTmp → c ≠ cAcc → mrun (lamPart k) f c = f c) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun j hj => by omega, fun c _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set g := mrun (lamPart k) f with hg
    have hsp : lamPart (k + 1) = lamPart k ++ lamBlock k := by simp [lamPart, List.range_succ]
    rw [hsp]
    -- the block
    set T1 := (List.range k).map fun j => (((j + 1 : ℕ) : ℚ), cL j, cS (k - j))
    set g1 := mrun (dot cAcc cTmp T1) g with hg1
    have hg1acc : g1 cAcc = ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℚ) : ℝ) *
        ((numericLambdas S k).getD j 0 : ℝ) * (S (k - j) : ℝ) := by
      simp only [g1]
      rw [dot_run (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) _ (by
        intro x hx
        simp only [T1, List.mem_map, List.mem_range] at hx
        obtain ⟨j, -, rfl⟩ := hx
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), dotVal_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ih1 j hj, ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
        (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hS _ (by omega) (by omega)]
    have hg1o : ∀ c, c ≠ cAcc → c ≠ cTmp → g1 c = g c := fun c h1 h2 => dot_frame _ g c h1 h2
    have hblk : lamBlock k = dot cAcc cTmp T1 ++
        dot (cL k) cTmp [(1, cS (k + 1), cOne), (-(1 / ((k + 1 : ℕ) : ℚ)), cAcc, cOne)] := rfl
    have hfr2 : ∀ c, c ≠ cL k → c ≠ cTmp → mrun (lamBlock k) g c = g1 c := by
      intro c h1 h2; rw [hblk, mrun_append]; exact dot_frame _ g1 c h1 h2
    refine ⟨fun j hj => ?_, fun c hc hct hca => ?_⟩
    · rw [mrun_append, ← hg]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [hfr2 _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), ih1 j hjk,
          numericLambdas_getD_succ S k j hjk]
      · obtain rfl : j = k := by omega
        rw [hblk, mrun_append, dot_run (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) _ (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))]
        rw [← hg1]
        simp only [dotVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [hg1acc, hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hone, hS _ (by omega) (by omega), numericLambdas_getD_last]
        push_cast
        ring
    · rw [mrun_append, ← hg, hfr2 c (hc k) hct, hg1o c hca hct, ih2 c hc hct hca]

/-- Cells of the `Dλ`-part. -/
theorem dlamPart_run (m : ℕ) (S DS : ℕ → ℚ) (f : ℕ → ℝ) (hone : f cOne = 1)
    (hS : ∀ l, 1 ≤ l → l ≤ m → f (cS l) = S l) (hDS : ∀ l, 1 ≤ l → l ≤ m → f (cDS l) = DS l)
    (hL : ∀ j < m, f (cL j) = (numericLambdas S m).getD j 0) :
    ∀ k ≤ m, (∀ j < k, mrun (dlamPart k) f (cDL j) = (numericDLambdas S DS k).getD j 0) ∧
      (∀ c, (∀ j, c ≠ cDL j) → c ≠ cTmp → c ≠ cAcc → mrun (dlamPart k) f c = f c) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun j hj => by omega, fun c _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set g := mrun (dlamPart k) f with hg
    have hsp : dlamPart (k + 1) = dlamPart k ++ dlamBlock k := by simp [dlamPart, List.range_succ]
    rw [hsp]
    set T1 := (List.range k).map (fun j => (((j + 1 : ℕ) : ℚ), cDL j, cS (k - j))) ++
      (List.range k).map (fun j => (((j + 1 : ℕ) : ℚ), cL j, cDS (k - j)))
    set g1 := mrun (dot cAcc cTmp T1) g with hg1
    have hg1acc : g1 cAcc = ∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℚ) : ℝ) *
        (((numericDLambdas S DS k).getD j 0 : ℝ) * (S (k - j) : ℝ) +
          ((numericLambdas S k).getD j 0 : ℝ) * (DS (k - j) : ℝ)) := by
      simp only [g1]
      rw [dot_run (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) _ (by
        intro x hx
        simp only [T1, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
        dotVal_append, dotVal_range, dotVal_range, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ih1 j hj, ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
        (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hS _ (by omega) (by omega),
        ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
        ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
        hL j (by omega), hDS _ (by omega) (by omega),
        numericLambdas_getD_mono S j k m hj (by omega)]
      ring
    have hg1o : ∀ c, c ≠ cAcc → c ≠ cTmp → g1 c = g c := fun c h1 h2 => dot_frame _ g c h1 h2
    have hblk : dlamBlock k = dot cAcc cTmp T1 ++
        dot (cDL k) cTmp [(1, cDS (k + 1), cOne), (-(1 / ((k + 1 : ℕ) : ℚ)), cAcc, cOne)] := rfl
    have hfr2 : ∀ c, c ≠ cDL k → c ≠ cTmp → mrun (dlamBlock k) g c = g1 c := by
      intro c h1 h2; rw [hblk, mrun_append]; exact dot_frame _ g1 c h1 h2
    refine ⟨fun j hj => ?_, fun c hc hct hca => ?_⟩
    · rw [mrun_append, ← hg]
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [hfr2 _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), ih1 j hjk,
          numericDLambdas_getD_succ S DS k j hjk]
      · obtain rfl : j = k := by omega
        rw [hblk, mrun_append, dot_run (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) _ (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))]
        rw [← hg1]
        simp only [dotVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [hg1acc, hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hg1o _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          ih2 _ (fun j' => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
          hone, hDS _ (by omega) (by omega), numericDLambdas_getD_last]
        push_cast
        ring
    · rw [mrun_append, ← hg, hfr2 c (hc k) hct, hg1o c hca hct, ih2 c hc hct hca]

/-- The output block. -/
theorem outBlock_run (K : ℚ) (m : ℕ) (lc w o : ℕ → ℕ) (Lv : List ℚ) (Wv : ℚ) (f : ℕ → ℝ)
    (hone : f cOne = 1) (hW : f (w 0) = Wv) (hL : ∀ j < m, f (lc j) = Lv.getD j 0)
    (hot : o 0 ≠ cTmp) (hlo : ∀ j, lc j ≠ o 0 ∧ lc j ≠ cTmp) (hwo : w 0 ≠ o 0 ∧ w 0 ≠ cTmp)
    (hoo : o 0 ≠ cOne) :
    mrun (outBlock K m lc w o) f (o 0) = ((numericTaylor K m Lv + beta K m * Wv : ℚ) : ℝ) := by
  rw [outBlock, dot_run hot _ (by
    intro x hx
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨j, -, rfl⟩ | rfl
    · exact ⟨(hlo j).1, (hlo j).2, Ne.symm hoo, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
    · exact ⟨hwo.1, hwo.2, Ne.symm hoo, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩), dotVal_append, dotVal_range]
  simp only [dotVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hone, hW,
    numericTaylor]
  push_cast
  rw [Finset.sum_congr rfl fun j hj => by rw [hL j (Finset.mem_range.1 hj)]]
  ring_nf

end DetPermanentApprox.RAM.Num

end

-- ===== Sol_RAMNUM_sur =====
section

/-!
# NUMSUR: RAM subprograms for the numeric surrogate value and vertex derivative (worker RAMNUM)

* `numVal ad q r1 r2 K m` computes `numericSurrogate K m false M W` into cell `cOut`;
* `numDer ad q r1 r2 K m` computes `numericDSurrogate K m false M DM DW` into cell `cDout`.

Cells are placed by an injective `ad : ℕ → ℤ`; inputs `M j` (cell `cM j`, `1 ≤ j ≤ m`), `W` (`cW`),
`DM j` (`cDM j`), `DW` (`cDW`). Main theorems: `numVal_exec`, `numDer_exec`.
-/

namespace DetPermanentApprox.RAM.Num

open Function DetPermanentApprox.RAM DetPermanentApprox.RAM.SL DetPermanentApprox.Alg
  DetPermanentApprox.Main

/-! ## Zeroing -/

theorem mrun_zeros (l : List ℕ) (f : ℕ → ℝ) (c : ℕ) :
    mrun (l.map fun c => MI.cst c 0) f c = if c ∈ l then 0 else f c := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, mrun_cons, ih, List.mem_cons]
    by_cases h1 : c ∈ l
    · simp [h1]
    · by_cases h2 : c = a
      · subst h2; simp [MI.step, MI.dst, MI.val]
      · simp [h1, h2, MI.step, MI.dst]

theorem mrun_zeroPart (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (c : ℕ) :
    mrun (zeroPart m P) f c = if c < NN m ∧ ¬ P c then 0 else f c := by
  rw [zeroPart, mrun_zeros]
  simp

theorem MOK_zeros {okR : ℝ → Prop} {okP : ℤ → Prop} (ad : ℕ → ℤ) (h0 : okR 0) (l : List ℕ)
    (hP : ∀ c ∈ l, okP (ad c)) (f : ℕ → ℝ) : MOK okR okP ad (l.map fun c => MI.cst c 0) f := by
  induction l generalizing f with
  | nil => trivial
  | cons a l ih =>
    refine ⟨⟨by simpa [MI.val] using h0, fun c hc => ?_, fun d a b h => by cases h⟩,
      ih (fun c hc => hP c (List.mem_cons_of_mem _ hc)) _⟩
    simp [MI.cells] at hc; rw [hc]; exact hP a List.mem_cons_self

/-! ## Functional correctness -/

theorem core1_run (K : ℚ) (m : ℕ) (M : ℕ → ℚ) (W : ℚ) (f : ℕ → ℝ)
    (hM : ∀ j, 1 ≤ j → j ≤ m → f (cM j) = M j) (hW : f cW = W) :
    mrun (core1 K m) f cOut = ((numericSurrogate K m false M W : ℚ) : ℝ) ∧
      (∀ l, 1 ≤ l → l ≤ m → mrun (core1 K m) f (cS l) = numericS K M l) ∧
      (∀ j < m, mrun (core1 K m) f (cL j) = (numericLambdas (numericS K M) m).getD j 0) ∧
      mrun (core1 K m) f cOne = 1 ∧
      (∀ c, (∀ l, c ≠ cS l) → (∀ j, c ≠ cL j) → c ≠ cTmp → c ≠ cAcc → c ≠ cOut → c ≠ cOne →
        mrun (core1 K m) f c = f c) := by
  simp only [core1, mrun_append]
  set f1 := mrun [MI.cst cOne 1] f with hf1
  have hf1o : f1 cOne = 1 := by simp [f1, MI.step, MI.dst, MI.val]
  have hf1x : ∀ c, c ≠ cOne → f1 c = f c := fun c h => by
    simp [f1, MI.step, MI.dst, update_of_ne h]
  obtain ⟨hs1, hs2⟩ := sPart_run cM cS K m M f1 (fun a b h => by unfold cS at h; omega)
    (fun l j => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun j => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) hf1o
    (fun j h1 h2 => by rw [hf1x _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hM j h1 h2]) m le_rfl
  set f2 := mrun (sPart cM cS K m) f1 with hf2
  have hf2o : f2 cOne = 1 := by rw [hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hf1o]
  obtain ⟨hl1, hl2⟩ := lamPart_run m (numericS K M) f2 hf2o hs1 m le_rfl
  set f3 := mrun (lamPart m) f2 with hf3
  have hf3o : f3 cOne = 1 := by rw [hl2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hf2o]
  have hf3W : f3 cW = W := by
    rw [hl2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hf1x _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hW]
  have hout := outBlock_run K m cL (fun _ => cW) (fun _ => cOut)
    (numericLambdas (numericS K M) m) W f3 hf3o hf3W hl1 (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
    (fun j => ⟨by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩) ⟨by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
  have hofr : ∀ c, c ≠ cOut → c ≠ cTmp →
      mrun (outBlock K m cL (fun _ => cW) (fun _ => cOut)) f3 c = f3 c :=
    fun c h1 h2 => dot_frame _ f3 c h1 h2
  refine ⟨?_, fun l h1 h2 => ?_, fun j hj => ?_, ?_, fun c hS hL ht ha ho h1 => ?_⟩
  · rw [hout]; simp [numericSurrogate]
  · rw [hofr _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hl2 _ (fun j => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hs1 l h1 h2]
  · rw [hofr _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hl1 j hj]
  · rw [hofr _ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hf3o]
  · rw [hofr c ho ht, hl2 c hL ht ha, hs2 c hS ht, hf1x c h1]

theorem valProg_run (K : ℚ) (m : ℕ) (M : ℕ → ℚ) (W : ℚ) (f : ℕ → ℝ)
    (hM : ∀ j, 1 ≤ j → j ≤ m → f (cM j) = M j) (hW : f cW = W) :
    mrun (valProg K m) f cOut = ((numericSurrogate K m false M W : ℚ) : ℝ) ∧
      (∀ j, 1 ≤ j → j ≤ m → mrun (valProg K m) f (cM j) = f (cM j)) ∧
      mrun (valProg K m) f cW = f cW := by
  have hz : ∀ c, isInV m c → mrun (zeroPart m (isInV m)) f c = f c := fun c hc => by
    rw [mrun_zeroPart]; simp [hc]
  have hzM : ∀ j, 1 ≤ j → j ≤ m → mrun (zeroPart m (isInV m)) f (cM j) = M j := fun j h1 h2 => by
    rw [hz _ (Or.inr ⟨j, h1, h2, rfl⟩), hM j h1 h2]
  have hzW : mrun (zeroPart m (isInV m)) f cW = W := by rw [hz _ (Or.inl rfl), hW]
  obtain ⟨c1, -, -, -, c5⟩ := core1_run K m M W _ hzM hzW
  simp only [valProg, mrun_append]
  refine ⟨c1, fun j h1 h2 => ?_, ?_⟩
  · rw [c5 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hz _ (Or.inr ⟨j, h1, h2, rfl⟩)]
  · rw [c5 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hz _ (Or.inl rfl)]

theorem derProg_run (K : ℚ) (m : ℕ) (M DM : ℕ → ℚ) (DW : ℚ) (f : ℕ → ℝ)
    (hM : ∀ j, 1 ≤ j → j ≤ m → f (cM j) = M j) (hDM : ∀ j, 1 ≤ j → j ≤ m → f (cDM j) = DM j)
    (hDW : f cDW = DW) :
    mrun (derProg K m) f cDout = ((numericDSurrogate K m false M DM DW : ℚ) : ℝ) ∧
      (∀ j, 1 ≤ j → j ≤ m → mrun (derProg K m) f (cM j) = f (cM j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → mrun (derProg K m) f (cDM j) = f (cDM j)) ∧
      mrun (derProg K m) f cDW = f cDW := by
  set g0 := mrun (zeroPart m (isInD m)) f with hg0
  have hz : ∀ c, isInD m c → g0 c = f c := fun c hc => by
    rw [hg0, mrun_zeroPart]; simp [hc]
  have hzM : ∀ j, 1 ≤ j → j ≤ m → g0 (cM j) = M j := fun j h1 h2 => by
    rw [hz _ (Or.inr ⟨j, h1, h2, Or.inl rfl⟩), hM j h1 h2]
  -- `W` is irrelevant for the derivative; use the zeroed value
  obtain ⟨-, c2, c3, c4, c5⟩ := core1_run K m M 0 g0 hzM (by
    rw [hg0, mrun_zeroPart, if_pos ⟨by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), fun h => by
      rcases h with h | ⟨j, -, -, h | h⟩ <;> revert h <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩]; simp)
  set g1 := mrun (core1 K m) g0 with hg1
  have hg1x : ∀ c, (∀ l, c ≠ cS l) → (∀ j, c ≠ cL j) → c ≠ cTmp → c ≠ cAcc → c ≠ cOut →
      c ≠ cOne → g1 c = f c → True := fun _ _ _ _ _ _ _ _ => trivial
  clear hg1x
  have hg1DM : ∀ j, 1 ≤ j → j ≤ m → g1 (cDM j) = DM j := fun j h1 h2 => by
    rw [c5 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hz _ (Or.inr ⟨j, h1, h2, Or.inr rfl⟩), hDM j h1 h2]
  have hg1DW : g1 cDW = DW := by
    rw [c5 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hz _ (Or.inl rfl), hDW]
  obtain ⟨hs1, hs2⟩ := sPart_run cDM cDS K m DM g1 (fun a b h => by unfold cDS at h; omega)
    (fun l j => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun j => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) c4
    hg1DM m le_rfl
  set g2 := mrun (sPart cDM cDS K m) g1 with hg2
  have hg2o : g2 cOne = 1 := by rw [hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), c4]
  have hg2S : ∀ l, 1 ≤ l → l ≤ m → g2 (cS l) = numericS K M l := fun l h1 h2 => by
    rw [hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), c2 l h1 h2]
  have hg2L : ∀ j < m, g2 (cL j) = (numericLambdas (numericS K M) m).getD j 0 := fun j hj => by
    rw [hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), c3 j hj]
  obtain ⟨hd1, hd2⟩ := dlamPart_run m (numericS K M) (numericS K DM) g2 hg2o hg2S hs1 hg2L m le_rfl
  set g3 := mrun (dlamPart m) g2 with hg3
  have hg3o : g3 cOne = 1 := by rw [hd2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hg2o]
  have hg3W : g3 cDW = DW := by
    rw [hd2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)), hs2 _ (fun l => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)),
      hg1DW]
  have hout := outBlock_run K m cDL (fun _ => cDW) (fun _ => cDout)
    (numericDLambdas (numericS K M) (numericS K DM) m) DW g3 hg3o hg3W hd1 (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
    (fun j => ⟨by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩) ⟨by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩ (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
  have hofr : ∀ c, c ≠ cDout → c ≠ cTmp →
      mrun (outBlock K m cDL (fun _ => cDW) (fun _ => cDout)) g3 c = g3 c :=
    fun c h1 h2 => dot_frame _ g3 c h1 h2
  have hfin : ∀ c, isInD m c → mrun (derProg K m) f c = f c := by
    intro c hc
    have hne : ∀ l, c ≠ cS l ∧ c ≠ cL l ∧ c ≠ cDS l ∧ c ≠ cDL l := by
      intro l
      rcases hc with rfl | ⟨j, -, -, rfl | rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)
    have hne2 : c ≠ cTmp ∧ c ≠ cAcc ∧ c ≠ cOut ∧ c ≠ cOne ∧ c ≠ cDout := by
      rcases hc with rfl | ⟨j, -, -, rfl | rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)
    simp only [derProg, core2, mrun_append]
    rw [← hg0, ← hg1, ← hg2, ← hg3, hofr c hne2.2.2.2.2 hne2.1,
      hd2 c (fun l => (hne l).2.2.2) hne2.1 hne2.2.1, hs2 c (fun l => (hne l).2.2.1) hne2.1,
      c5 c (fun l => (hne l).1) (fun l => (hne l).2.1) hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2.1,
      hz c hc]
  refine ⟨?_, fun j h1 h2 => hfin _ (Or.inr ⟨j, h1, h2, Or.inl rfl⟩),
    fun j h1 h2 => hfin _ (Or.inr ⟨j, h1, h2, Or.inr rfl⟩), hfin _ (Or.inl rfl)⟩
  simp only [derProg, core2, mrun_append]
  rw [← hg0, ← hg1, ← hg2, ← hg3, hout]
  simp [numericDSurrogate]

/-! ## Well-formedness, lengths -/

/-- A bound on the lengths of all program constants. -/
noncomputable def constLen (K : ℚ) (m : ℕ) : ℕ :=
  4 + rationalLength (beta K m) +
    ∑ l ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 2),
      rationalLength (rho K ^ (j + 1) * ((l - 1).choose j : ℚ)) +
    ∑ j ∈ Finset.range (m + 2), (rationalLength (zstar K ^ (j + 1)) +
      rationalLength (((j + 1 : ℕ) : ℚ)) + rationalLength (-(1 / ((j + 1 : ℕ) : ℚ))))

section consts
variable (K : ℚ) (m : ℕ)

theorem constLen_two : 2 ≤ constLen K m := by unfold constLen; omega

theorem constLen_one : rationalLength 1 ≤ constLen K m := by
  rw [rationalLength_one]; exact constLen_two K m

theorem constLen_beta : rationalLength (beta K m) ≤ constLen K m := by unfold constLen; omega

theorem constLen_rho {l j : ℕ} (hl : l < m + 2) (hj : j < m + 2) :
    rationalLength (rho K ^ (j + 1) * ((l - 1).choose j : ℚ)) ≤ constLen K m := by
  have h1 := Finset.single_le_sum (f := fun j => rationalLength (rho K ^ (j + 1) *
    ((l - 1).choose j : ℚ))) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  have h2 := Finset.single_le_sum (f := fun l => ∑ j ∈ Finset.range (m + 2),
    rationalLength (rho K ^ (j + 1) * ((l - 1).choose j : ℚ))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hl)
  unfold constLen; omega

theorem constLen_j {j : ℕ} (hj : j < m + 2) :
    rationalLength (zstar K ^ (j + 1)) ≤ constLen K m ∧
      rationalLength (((j + 1 : ℕ) : ℚ)) ≤ constLen K m ∧
      rationalLength (-(1 / ((j + 1 : ℕ) : ℚ))) ≤ constLen K m := by
  have h1 := Finset.single_le_sum (f := fun j => rationalLength (zstar K ^ (j + 1)) +
      rationalLength (((j + 1 : ℕ) : ℚ)) + rationalLength (-(1 / ((j + 1 : ℕ) : ℚ))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  unfold constLen; omega

end consts

theorem Good_sPart (src dst : ℕ → ℕ) (K : ℚ) (m : ℕ) (hs : ∀ j ≤ m, src j < NN m)
    (hd : ∀ l ≤ m, dst l < NN m) : Good (NN m) (constLen K m) (sPart src dst K m) :=
  Good_flatMap _ _ fun l hl => by
    rw [List.mem_range] at hl
    exact Good_dot (hd _ (by omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => by
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨constLen_rho K m (by omega) (by omega), hs _ (by omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩

theorem Good_lamPart (K : ℚ) (m : ℕ) : Good (NN m) (constLen K m) (lamPart m) :=
  Good_flatMap _ _ fun l hl => by
    rw [List.mem_range] at hl
    refine Good_append (Good_dot (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => ?_)
      (Good_dot (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => ?_)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨(constLen_j K m (j := j) (by omega)).2.1, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨constLen_one K m, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
      · exact ⟨(constLen_j K m (j := l) (by omega)).2.2, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩

theorem Good_dlamPart (K : ℚ) (m : ℕ) : Good (NN m) (constLen K m) (dlamPart m) :=
  Good_flatMap _ _ fun l hl => by
    rw [List.mem_range] at hl
    refine Good_append (Good_dot (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => ?_)
      (Good_dot (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => ?_)
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨(constLen_j K m (j := j) (by omega)).2.1, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
      · exact ⟨(constLen_j K m (j := j) (by omega)).2.1, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨constLen_one K m, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
      · exact ⟨(constLen_j K m (j := l) (by omega)).2.2, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega), by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩

theorem Good_outBlock (K : ℚ) (m : ℕ) (lc w o : ℕ → ℕ) (hl : ∀ j < m, lc j < NN m)
    (hw : w 0 < NN m) (ho : o 0 < NN m) : Good (NN m) (constLen K m) (outBlock K m lc w o) :=
  Good_dot ho (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_two K m) fun x hx => by
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl
    · exact ⟨(constLen_j K m (j := j) (by omega)).1, hl j hj, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩
    · exact ⟨constLen_beta K m, hw, by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)⟩

theorem Good_core1 (K : ℚ) (m : ℕ) : Good (NN m) (constLen K m) (core1 K m) :=
  Good_append (Good_append (Good_append (Good_cst (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (constLen_one K m))
    (Good_sPart cM cS K m (fun j hj => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l hl => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)))) (Good_lamPart K m))
    (Good_outBlock K m cL _ _ (fun j hj => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)))

theorem Good_core2 (K : ℚ) (m : ℕ) : Good (NN m) (constLen K m) (core2 K m) :=
  Good_append (Good_append (Good_sPart cDM cDS K m (fun j hj => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (fun l hl => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)))
    (Good_dlamPart K m)) (Good_outBlock K m cDL _ _ (fun j hj => by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)) (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega)))

theorem zeroPart_cells (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ i ∈ zeroPart m P, ∀ c ∈ i.cells, c < NN m := by
  intro i hi c hc
  simp only [zeroPart, List.mem_map, List.mem_filter, List.mem_range] at hi
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hi
  simp [MI.cells] at hc; omega

theorem length_zeroPart (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (zeroPart m P).length ≤ NN m := by
  simp only [zeroPart, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_sPart (src dst : ℕ → ℕ) (K : ℚ) (m : ℕ) :
    (sPart src dst K m).length ≤ m * (4 * m + 1) := by
  have := length_flatMap_le (List.range m) (fun l => sBlock src dst K (l + 1)) (4 * m + 1)
    (fun l hl => by
      rw [List.mem_range] at hl
      simp only [sBlock, length_dot, List.length_map, List.length_range]; omega)
  simpa [sPart] using this

theorem length_lamPart (m : ℕ) : (lamPart m).length ≤ m * (4 * m + 10) := by
  have := length_flatMap_le (List.range m) lamBlock (4 * m + 10) (fun l hl => by
      rw [List.mem_range] at hl
      simp only [lamBlock, List.length_append, length_dot, List.length_map, List.length_range,
        List.length_cons, List.length_nil]; omega)
  simpa [lamPart] using this

theorem length_dlamPart (m : ℕ) : (dlamPart m).length ≤ m * (8 * m + 10) := by
  have := length_flatMap_le (List.range m) dlamBlock (8 * m + 10) (fun l hl => by
      rw [List.mem_range] at hl
      simp only [dlamBlock, List.length_append, length_dot, List.length_map, List.length_range,
        List.length_cons, List.length_nil]; omega)
  simpa [dlamPart] using this

theorem length_outBlock (K : ℚ) (m : ℕ) (lc w o : ℕ → ℕ) :
    (outBlock K m lc w o).length = 4 * m + 5 := by
  simp only [outBlock, length_dot, List.length_append, List.length_map, List.length_range,
    List.length_singleton]; ring

theorem length_core1 (K : ℚ) (m : ℕ) : (core1 K m).length ≤ 20 * (m + 1) ^ 2 := by
  simp only [core1, List.length_append, length_outBlock, List.length_singleton]
  have := length_sPart cM cS K m; have := length_lamPart m
  nlinarith

theorem length_core2 (K : ℚ) (m : ℕ) : (core2 K m).length ≤ 20 * (m + 1) ^ 2 := by
  simp only [core2, List.length_append, length_outBlock]
  have := length_sPart cDM cDS K m; have := length_dlamPart m
  nlinarith

/-- Length bound for every value written by the numeric programs. -/
noncomputable def numBound (K : ℚ) (m Λ : ℕ) : ℕ := 4 ^ (40 * (m + 1) ^ 2) * (constLen K m + Λ + 2)

/-! ## RAM statements -/

/-- The value subprogram. -/
noncomputable def numVal (ad : ℕ → ℤ) (q r1 r2 : ℕ) (K : ℚ) (m : ℕ) : Stmt :=
  mcode ad q r1 r2 (valProg K m)

/-- The derivative subprogram. -/
noncomputable def numDer (ad : ℕ → ℤ) (q r1 r2 : ℕ) (K : ℚ) (m : ℕ) : Stmt :=
  mcode ad q r1 r2 (derProg K m)

/-- Generic: zeroing followed by core code. -/
theorem zero_core_exec {okR : ℝ → Prop} {okP : ℤ → Prop} (ad : ℕ → ℤ) (hinj : Injective ad)
    {q r1 r2 : ℕ} (h12 : r1 ≠ r2) (K : ℚ) (m Λ : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (core : List MI) (hgood : Good (NN m) (constLen K m) core)
    (hlen : core.length ≤ 40 * (m + 1) ^ 2) {σ : St} (hσ : RegBound okR okP σ)
    (hin : ∀ c < NN m, P c → ∃ x : ℚ, σ.mem (ad c) = x ∧ rationalLength x ≤ Λ)
    (hR : ∀ x : ℚ, rationalLength x ≤ numBound K m Λ → okR x)
    (hP : ∀ c < NN m, okP (ad c)) :
    ∃ σ', Exec (RegBound okR okP) (mcode ad q r1 r2 (zeroPart m P ++ core)) σ σ'
        (mcost (zeroPart m P ++ core)) ∧
      Rel ad σ' (mrun (zeroPart m P ++ core) (fun c => σ.mem (ad c))) ∧
      LenOK (NN m) (numBound K m Λ) (mrun (zeroPart m P ++ core) (fun c => σ.mem (ad c))) ∧
      (∀ x, (∀ c, x ≠ ad c) → σ'.mem x = σ.mem x) ∧
      (∀ r, r ≠ r1 → r ≠ r2 → σ'.regs r = σ.regs r) ∧
      (∀ p, p ≠ q → σ'.ptrs p = σ.ptrs p) := by
  set f : ℕ → ℝ := fun c => σ.mem (ad c)
  set X := constLen K m + Λ + 2
  have hpow : 4 ^ core.length * X ≤ numBound K m Λ :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hlen)
  have hX : LenOK (NN m) X (mrun (zeroPart m P) f) := by
    intro c hc
    rw [mrun_zeroPart]
    by_cases hPc : P c
    · rw [if_neg (fun h => h.2 hPc)]
      obtain ⟨x, hx, hl⟩ := hin c hc hPc
      exact ⟨x, hx, by omega⟩
    · rw [if_pos ⟨hc, hPc⟩]; exact ⟨0, by simp, by rw [rationalLength_zero]; omega⟩
  have h0R : okR 0 := by
    have h2 : 2 ≤ numBound K m Λ := by
      unfold numBound
      have := Nat.one_le_pow (40 * (m + 1) ^ 2) 4 (by norm_num); nlinarith
    simpa using hR 0 (by rw [rationalLength_zero]; exact h2)
  have hok : MOK okR okP ad (zeroPart m P ++ core) f := by
    rw [MOK_append]
    refine ⟨MOK_zeros ad h0R _ (fun c hc => hP c (by simp at hc; omega)) f, ?_⟩
    exact MOK_of_len ad (N := NN m) (Λ := constLen K m) (X := X) (by omega) core hgood.1 hX
      (fun x hx => hR x (hx.trans hpow)) (fun i hi c hc => hP c (hgood.2.1 i hi c hc))
      (fun i hi => hgood.2.2 i hi)
  obtain ⟨σ', e, hrel, hm, hr, hp⟩ := mcode_exec ad hinj h12 _ hσ (fun c => rfl) hok
  refine ⟨σ', e, hrel, ?_, hm, hr, hp⟩
  rw [mrun_append]
  exact (mrun_len (by omega) core hgood.1 hX).mono hpow

theorem mcost_zero_core (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (core : List MI)
    (hlen : core.length ≤ 40 * (m + 1) ^ 2) : mcost (zeroPart m P ++ core) ≤ 450 * (m + 1) ^ 2 := by
  refine (mcost_le _).trans ?_
  rw [List.length_append]
  have := length_zeroPart m P
  unfold NN at this
  nlinarith

/-- **NUMSUR value.** The subprogram `numVal` writes `numericSurrogate K m false M W` into cell
`cOut`, in at most `450 (m+1)²` steps; every value it writes is a rational of length
`≤ numBound K m Λ` when the inputs have length `≤ Λ`. Only cells of `ad`, registers `r1 r2`, and
pointer `q` change; the input cells are preserved. -/
theorem numVal_exec {okR : ℝ → Prop} {okP : ℤ → Prop} (ad : ℕ → ℤ) (hinj : Injective ad)
    {q r1 r2 : ℕ} (h12 : r1 ≠ r2) (K : ℚ) (m : ℕ) (M : ℕ → ℚ) (W : ℚ) (Λ : ℕ) {σ : St}
    (hσ : RegBound okR okP σ)
    (hM : ∀ j, 1 ≤ j → j ≤ m → σ.mem (ad (cM j)) = M j) (hW : σ.mem (ad cW) = W)
    (hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (M j) ≤ Λ) (hWL : rationalLength W ≤ Λ)
    (hR : ∀ x : ℚ, rationalLength x ≤ numBound K m Λ → okR x)
    (hP : ∀ c < NN m, okP (ad c)) :
    ∃ σ' t, Exec (RegBound okR okP) (numVal ad q r1 r2 K m) σ σ' t ∧ t ≤ 450 * (m + 1) ^ 2 ∧
      σ'.mem (ad cOut) = numericSurrogate K m false M W ∧
      rationalLength (numericSurrogate K m false M W) ≤ numBound K m Λ ∧
      (∀ j, 1 ≤ j → j ≤ m → σ'.mem (ad (cM j)) = σ.mem (ad (cM j))) ∧
      σ'.mem (ad cW) = σ.mem (ad cW) ∧
      (∀ x, (∀ c, x ≠ ad c) → σ'.mem x = σ.mem x) ∧
      (∀ r, r ≠ r1 → r ≠ r2 → σ'.regs r = σ.regs r) ∧
      (∀ p, p ≠ q → σ'.ptrs p = σ.ptrs p) := by
  have hlen : (core1 K m).length ≤ 40 * (m + 1) ^ 2 := (length_core1 K m).trans (by nlinarith)
  obtain ⟨σ', e, hrel, hL, hm, hr, hp⟩ := zero_core_exec ad hinj h12 K m Λ (isInV m) (core1 K m)
    (Good_core1 K m) hlen hσ (fun c hc hP' => by
      rcases hP' with rfl | ⟨j, h1, h2, rfl⟩
      · exact ⟨W, hW, hWL⟩
      · exact ⟨M j, hM j h1 h2, hML j h1 h2⟩) hR hP
  obtain ⟨v1, v2, v3⟩ := valProg_run K m M W (fun c => σ.mem (ad c)) hM hW
  have hout : σ'.mem (ad cOut) = numericSurrogate K m false M W := by
    rw [hrel cOut]; exact v1
  refine ⟨σ', _, e, mcost_zero_core m _ _ hlen, hout, ?_, fun j h1 h2 => ?_, ?_, hm, hr, hp⟩
  · obtain ⟨x, hx, hl⟩ := hL cOut (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
    have : x = numericSurrogate K m false M W := by
      have := v1; rw [valProg] at this; rw [this] at hx; exact_mod_cast hx.symm
    rw [← this]; exact hl
  · rw [hrel]; exact v2 j h1 h2
  · rw [hrel]; exact v3

/-- **NUMSUR derivative.** The subprogram `numDer` writes `numericDSurrogate K m false M DM DW`
into cell `cDout`, in at most `450 (m+1)²` steps, with the same frame and length guarantees. -/
theorem numDer_exec {okR : ℝ → Prop} {okP : ℤ → Prop} (ad : ℕ → ℤ) (hinj : Injective ad)
    {q r1 r2 : ℕ} (h12 : r1 ≠ r2) (K : ℚ) (m : ℕ) (M DM : ℕ → ℚ) (DW : ℚ) (Λ : ℕ) {σ : St}
    (hσ : RegBound okR okP σ)
    (hM : ∀ j, 1 ≤ j → j ≤ m → σ.mem (ad (cM j)) = M j)
    (hDM : ∀ j, 1 ≤ j → j ≤ m → σ.mem (ad (cDM j)) = DM j) (hDW : σ.mem (ad cDW) = DW)
    (hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (M j) ≤ Λ)
    (hDML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (DM j) ≤ Λ) (hDWL : rationalLength DW ≤ Λ)
    (hR : ∀ x : ℚ, rationalLength x ≤ numBound K m Λ → okR x)
    (hP : ∀ c < NN m, okP (ad c)) :
    ∃ σ' t, Exec (RegBound okR okP) (numDer ad q r1 r2 K m) σ σ' t ∧ t ≤ 450 * (m + 1) ^ 2 ∧
      σ'.mem (ad cDout) = numericDSurrogate K m false M DM DW ∧
      rationalLength (numericDSurrogate K m false M DM DW) ≤ numBound K m Λ ∧
      (∀ j, 1 ≤ j → j ≤ m → σ'.mem (ad (cM j)) = σ.mem (ad (cM j))) ∧
      (∀ j, 1 ≤ j → j ≤ m → σ'.mem (ad (cDM j)) = σ.mem (ad (cDM j))) ∧
      σ'.mem (ad cDW) = σ.mem (ad cDW) ∧
      (∀ x, (∀ c, x ≠ ad c) → σ'.mem x = σ.mem x) ∧
      (∀ r, r ≠ r1 → r ≠ r2 → σ'.regs r = σ.regs r) ∧
      (∀ p, p ≠ q → σ'.ptrs p = σ.ptrs p) := by
  have hlen : (core1 K m ++ core2 K m).length ≤ 40 * (m + 1) ^ 2 := by
    rw [List.length_append]
    have := length_core1 K m; have := length_core2 K m; nlinarith
  obtain ⟨σ', e, hrel, hL, hm, hr, hp⟩ := zero_core_exec ad hinj h12 K m Λ (isInD m)
    (core1 K m ++ core2 K m) (Good_append (Good_core1 K m) (Good_core2 K m)) hlen hσ
    (fun c hc hP' => by
      rcases hP' with rfl | ⟨j, h1, h2, rfl | rfl⟩
      · exact ⟨DW, hDW, hDWL⟩
      · exact ⟨M j, hM j h1 h2, hML j h1 h2⟩
      · exact ⟨DM j, hDM j h1 h2, hDML j h1 h2⟩) hR hP
  obtain ⟨v1, v2, v3, v4⟩ := derProg_run K m M DM DW (fun c => σ.mem (ad c)) hM hDM hDW
  have hout : σ'.mem (ad cDout) = numericDSurrogate K m false M DM DW := by
    rw [hrel cDout]; exact v1
  refine ⟨σ', _, e, mcost_zero_core m _ _ hlen, hout, ?_, fun j h1 h2 => ?_, fun j h1 h2 => ?_,
    ?_, hm, hr, hp⟩
  · obtain ⟨x, hx, hl⟩ := hL cDout (by ((try simp only [DetPermanentApprox.RAM.Num.cOne, DetPermanentApprox.RAM.Num.cTmp, DetPermanentApprox.RAM.Num.cOut, DetPermanentApprox.RAM.Num.cDout, DetPermanentApprox.RAM.Num.cW, DetPermanentApprox.RAM.Num.cDW, DetPermanentApprox.RAM.Num.cAcc, DetPermanentApprox.RAM.Num.cM, DetPermanentApprox.RAM.Num.cS, DetPermanentApprox.RAM.Num.cL, DetPermanentApprox.RAM.Num.cDM, DetPermanentApprox.RAM.Num.cDS, DetPermanentApprox.RAM.Num.cDL, DetPermanentApprox.RAM.Num.NN, ne_eq] at *) <;> omega))
    have : x = numericDSurrogate K m false M DM DW := by
      have := v1; rw [derProg] at this; rw [this] at hx; exact_mod_cast hx.symm
    rw [← this]; exact hl
  · rw [hrel]; exact v2 j h1 h2
  · rw [hrel]; exact v3 j h1 h2
  · rw [hrel]; exact v4

end DetPermanentApprox.RAM.Num

end


