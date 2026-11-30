-- Prove2me | Definitions.hex_88.hex_0c.Def_EvenCycleListing723_RAM_Layout
-- name    : EvenCycleListing723_RAM_Layout
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:20:58.154742+00:00
-- url     : https://prove2.me/theorems/880c7257-f9eb-40b4-b4cc-0da5f37a2617
-- title:
--   Memory layout of the cycle-listing light program
-- statement:
--   Twenty interleaved arrays: index $i$ of array $r<20$ lives at cell $1+n^2+r+20i$, after the input ($n$ in cell $0$, adjacency matrix in cells $1,\dots,n^2$). Expression helpers, value lemmas, and a safety lemma reducing expression safety to bounds on stored values.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_51.hex_36.Def_EvenCycleListing723_RAM_LightLib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ECL
open Light

/-! ## Nonnegative bounded states -/

/-- All locals and all memory cells lie in `[0, B]`. -/
def PB (B : ℤ) (σ : State) : Prop := (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ B) ∧ ∀ a, 0 ≤ σ.mem a ∧ σ.mem a ≤ B

theorem PB.bnd {B : ℤ} {σ : State} (h : PB B σ) : Bnd B σ :=
  ⟨fun x => abs_le.mpr ⟨by linarith [(h.1 x).1, (h.1 x).2], (h.1 x).2⟩,
   fun a => abs_le.mpr ⟨by linarith [(h.2 a).1, (h.2 a).2], (h.2 a).2⟩⟩

def _root_.Light.Expr.eclOK (e : Expr) : Bool :=
  e.eclAddrOK && decide (e.eclDg ≤ 4) && decide (e.eclCf ≤ 4096)

theorem Expr.val_nonneg_of_noSub {B : ℤ} {σ : State} (h : PB B σ) :
    ∀ e : Expr, e.eclNoSub = true → 0 ≤ e.val σ
  | .const n, _ => by simp [Expr.val]
  | .var x, _ => (h.1 x).1
  | .load a, _ => (h.2 _).1
  | .op .add a b, he => by
      simp only [Expr.eclNoSub, Bool.and_eq_true] at he
      simp only [Expr.val, Op.eval]
      have := Expr.val_nonneg_of_noSub h a he.1
      have := Expr.val_nonneg_of_noSub h b he.2
      positivity
  | .op .mul a b, he => by
      simp only [Expr.eclNoSub, Bool.and_eq_true] at he
      simp only [Expr.val, Op.eval]
      have := Expr.val_nonneg_of_noSub h a he.1
      have := Expr.val_nonneg_of_noSub h b he.2
      positivity
  | .op .sub _ _, he => by simp [Expr.eclNoSub] at he

/-- The standing limits: words hold `2^20 B^4`, and all addresses of small shape are in range. -/
structure LimOK (lim : Limits) (B : ℤ) : Prop where
  one_le : 1 ≤ B
  space : (4096 : ℤ) * B ^ 3 < lim.space
  word : (4096 : ℤ) * B ^ 4 ≤ lim.word

theorem Expr.loadsOK_of {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B) :
    ∀ e : Expr, e.eclAddrOK = true → e.eclCLe B → e.eclLOK lim σ
  | .const _, _, _ => trivial
  | .var _, _, _ => trivial
  | .load a, he, hc => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
      refine ⟨Expr.loadsOK_of h hl a h1 hc, Expr.val_nonneg_of_noSub h a h2, ?_⟩
      have hv := a.eclAbs h.bnd hl.one_le hc
      have hB := hl.one_le
      have e1 : B ^ a.eclDg ≤ B ^ 3 := pow_mono_B hB h3
      have e2 : (a.eclCf : ℤ) ≤ 4096 := by exact_mod_cast h4
      have e3 : (0 : ℤ) ≤ B ^ a.eclDg := by positivity
      have : (a.eclCf : ℤ) * B ^ a.eclDg ≤ 4096 * B ^ 3 := by
        calc (a.eclCf : ℤ) * B ^ a.eclDg ≤ 4096 * B ^ a.eclDg := by gcongr
          _ ≤ 4096 * B ^ 3 := by gcongr
      have := hl.space
      have := (abs_le.mp hv).2
      omega
  | .op _ a b, he, hc => by
      simp only [Expr.eclAddrOK, Bool.and_eq_true] at he
      exact ⟨Expr.loadsOK_of h hl a he.1 hc.1, Expr.loadsOK_of h hl b he.2 hc.2⟩

/-- The main safety lemma: a well-formed expression with small constants is safe. -/
theorem Expr.safe {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B)
    (e : Expr) (he : e.eclOK = true) (hc : e.eclCLe B) : e.Safe lim σ := by
  simp only [Expr.eclOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  refine e.eclSafe h.bnd hl.one_le hl.word hc (Expr.loadsOK_of h hl e h1 hc) h1 ?_
  have hB := hl.one_le
  have e1 : B ^ e.eclDg ≤ B ^ 4 := pow_mono_B hB h2
  have e2 : (e.eclCf : ℤ) ≤ 4096 := by exact_mod_cast h3
  have e3 : (0 : ℤ) ≤ B ^ e.eclDg := by positivity
  calc (e.eclCf : ℤ) * B ^ e.eclDg ≤ 4096 * B ^ e.eclDg := by gcongr
    _ ≤ 4096 * B ^ 4 := by gcongr
    _ ≤ lim.word := hl.word

theorem Cond.safe {lim : Limits} {B : ℤ} {σ : State} (h : PB B σ) (hl : LimOK lim B)
    (c : Cond) (he : (match c with | .lt a b => a.eclOK && b.eclOK | .eq a b => a.eclOK && b.eclOK) = true)
    (hc : match c with | .lt a b => a.eclCLe B ∧ b.eclCLe B | .eq a b => a.eclCLe B ∧ b.eclCLe B) :
    c.Safe lim σ := by
  cases c with
  | lt a b =>
    simp only [Bool.and_eq_true] at he
    exact ⟨Expr.safe h hl a he.1 hc.1, Expr.safe h hl b he.2 hc.2⟩
  | eq a b =>
    simp only [Bool.and_eq_true] at he
    exact ⟨Expr.safe h hl a he.1 hc.1, Expr.safe h hl b he.2 hc.2⟩

/-! ## Memory layout: 20 interleaved arrays after the input -/

def cell (n r i : ℕ) : ℕ := 1 + n * n + r + 20 * i

def arr (n : ℕ) (σ : State) (r : ℕ) : ℕ → ℤ := fun i => σ.mem (cell n r i)

theorem cell_inj {n r r' i i' : ℕ} (hr : r < 20) (hr' : r' < 20) (h : cell n r i = cell n r' i') :
    r = r' ∧ i = i' := by
  unfold cell at h; omega

theorem cell_ne_input {n r i a : ℕ} (ha : a < 1 + n * n) : cell n r i ≠ a := by
  unfold cell; omega

/-! ## Program syntax helpers -/

def C (x : ℕ) : Expr := .const x
def V (x : ℕ) : Expr := .var x
def nE : Expr := .load (C 0)
def addE (a b : Expr) : Expr := .op .add a b
def subE (a b : Expr) : Expr := .op .sub a b
def mulE (a b : Expr) : Expr := .op .mul a b
/-- Address of cell `i` of array `r`. -/
def A (r : ℕ) (e : Expr) : Expr := addE (addE (addE (C 1) (mulE nE nE)) (C r)) (mulE (C 20) e)
def rdE (r : ℕ) (e : Expr) : Expr := .load (A r e)
def wr (r : ℕ) (e x : Expr) : Stmt := .store (A r e) x
/-- The input adjacency entry `[a][b]`. -/
def adjE (a b : Expr) : Expr := .load (addE (addE (C 1) (mulE a nE)) b)
def forL (x : ℕ) (lo hi : Expr) (body : Stmt) : Stmt :=
  .seq (.set x lo) (.while (.lt (V x) hi) (.seq body (.set x (addE (V x) (C 1)))))

@[simp] theorem val_C (σ : State) (x : ℕ) : (C x).val σ = x := rfl
@[simp] theorem val_V (σ : State) (x : ℕ) : (V x).val σ = σ.loc x := rfl
@[simp] theorem val_add (σ : State) (a b : Expr) : (addE a b).val σ = a.val σ + b.val σ := rfl
@[simp] theorem val_sub (σ : State) (a b : Expr) : (subE a b).val σ = a.val σ - b.val σ := rfl
@[simp] theorem val_mul (σ : State) (a b : Expr) : (mulE a b).val σ = a.val σ * b.val σ := rfl
@[simp] theorem val_nE (σ : State) : nE.val σ = σ.mem 0 := rfl

theorem val_A {σ : State} {n : ℕ} (h0 : σ.mem 0 = n) (r : ℕ) (e : Expr) :
    (A r e).val σ = 1 + (n : ℤ) * n + r + 20 * e.val σ := by
  simp [A, h0, Expr.val, Op.eval]

theorem val_A_nat {σ : State} {n : ℕ} (h0 : σ.mem 0 = n) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val σ = i) : (A r e).val σ = (cell n r i : ℤ) := by
  rw [val_A h0, hi]; simp [cell]

theorem val_rdE {σ : State} {n : ℕ} (h0 : σ.mem 0 = n) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val σ = i) : (rdE r e).val σ = arr n σ r i := by
  simp only [rdE, Expr.val]; rw [val_A_nat h0 r e i hi]; simp [arr]

theorem val_adjE {σ : State} {n : ℕ} (h0 : σ.mem 0 = n) (a b : Expr) (va vb : ℕ)
    (ha : a.val σ = va) (hb : b.val σ = vb) : (adjE a b).val σ = σ.mem (1 + va * n + vb) := by
  simp only [adjE, Expr.val, Op.eval]
  simp only [addE, mulE, Expr.val, Op.eval] at *
  rw [ha, hb, show nE.val σ = σ.mem 0 from rfl, h0]
  congr 1

/-- The memory after storing at array `r`, index `i`. -/
theorem arr_update {n r r' i j : ℕ} (hr : r < 20) (hr' : r' < 20) (σ : State) (v : ℤ) :
    arr n { σ with mem := Function.update σ.mem (cell n r i) v } r' j =
      if r' = r ∧ j = i then v else arr n σ r' j := by
  simp only [arr, Function.update_apply]
  by_cases h : r' = r ∧ j = i
  · rw [if_pos h, if_pos (by rw [h.1, h.2])]
  · rw [if_neg h, if_neg]
    intro he
    exact h (cell_inj hr' hr he)

end ECL


