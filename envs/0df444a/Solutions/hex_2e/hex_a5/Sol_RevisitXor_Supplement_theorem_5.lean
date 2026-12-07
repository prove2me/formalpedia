-- Prove2me | solution 1 for RevisitXor.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T07:43:56.435574+00:00
-- url     : https://prove2.me/submissions/908e875d-92bb-4011-9503-daff9a986463

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_af.hex_aa.Def_AffDisp4n_Circuit
import Definitions.hex_00.hex_b4.Def_AffDisp4n_Acyclic_eval

set_option autoImplicit false

open RevisitXor AffDisp4n

namespace RevisitXorThm5

/-! ### Signs and correlation -/

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_one : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn_zero, sgn_one, one_add_one]

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn_zero, sgn_one]

/-- The majority of three bits, as the polynomial `a + (a + b)(a + c)` over `𝔽₂`. -/
def maj (a b c : ZMod 2) : ZMod 2 := a + (a + b) * (a + c)

lemma corr_add_one_left {α : Type*} [Fintype α] (f g : α → ZMod 2) :
    corr (fun a => f a + 1) g = -corr f g := by
  unfold corr
  have : ∀ x, sgn (f x + 1 + g x) = -sgn (f x + g x) := fun x => by
    rw [add_right_comm, sgn_add, sgn_one]; ring
  simp [this, Finset.sum_neg_distrib]

/-- The two-copy correlation is the average over `x` of `(-1)^{f(x)}` times the one-copy
correlation of `C(x, ·)` with `f`. -/
lemma corr_two_copy {α : Type*} [Fintype α] (G : α → α → ZMod 2) (f : α → ZMod 2) :
    corr (fun xy : α × α => G xy.1 xy.2) (fun xy => f xy.1 + f xy.2) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * corr (G x) f := by
  have key : ∀ x y, sgn (G x y + (f x + f y)) = sgn (f x) * sgn (G x y + f y) := by
    intro x y
    rw [← sgn_add]; congr 1; ring
  unfold corr
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, mul_inv, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [key]; ring

lemma corr_sep {α : Type*} [Fintype α] (A B f : α → ZMod 2) :
    corr (fun xy : α × α => A xy.1 + B xy.2) (fun xy => f xy.1 + f xy.2) =
      corr A f * corr B f := by
  have key : ∀ x y, sgn (A x + B y + (f x + f y)) = sgn (A x + f x) * sgn (B y + f y) := by
    intro x y
    rw [← sgn_add]; congr 1; ring
  unfold corr
  rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, mul_inv]
  simp only [key]
  rw [← Finset.sum_mul_sum]
  ring

lemma abs_corr_add_const {α : Type*} [Fintype α] (A f : α → ZMod 2) (k : ZMod 2) :
    |corr (fun x => A x + k) f| = |corr A f| := by
  rcases zmod2_cases k with rfl | rfl
  · simp
  · rw [corr_add_one_left, abs_neg]

/-! ### Families of predictors -/

/-- The average sign of the family `H` at the point `x`. -/
noncomputable def pavg {α Y : Type} [Fintype Y] (H : Y → α → ZMod 2) (x : α) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ y, sgn (H y x)

/-- The average over the family `H` of the correlation with `f`, written as an average over
the points `x`. -/
noncomputable def score {α Y : Type} [Fintype α] [Fintype Y] (H : Y → α → ZMod 2)
    (f : α → ZMod 2) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * pavg H x

lemma abs_pavg_le_one {α Y : Type} [Fintype Y] (H : Y → α → ZMod 2) (x : α) :
    |pavg H x| ≤ 1 := by
  unfold pavg
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hc, mul_one]
    calc |∑ y, sgn (H y x)| ≤ ∑ y, |sgn (H y x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _y : Y, (1 : ℝ) := by simp [abs_sgn]
      _ = Fintype.card Y := by simp

lemma score_eq {α Y : Type} [Fintype α] [Fintype Y] (H : Y → α → ZMod 2) (f : α → ZMod 2) :
    score H f = (Fintype.card Y : ℝ)⁻¹ * ∑ y, corr (H y) f := by
  unfold score pavg corr
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sgn_add]; ring

/-- Some member of the family is at least as correlated with `f` as the average. -/
lemma exists_corr_ge {α Y : Type} [Fintype α] [Fintype Y] [Nonempty Y] (H : Y → α → ZMod 2)
    (f : α → ZMod 2) : ∃ y, score H f ≤ corr (H y) f := by
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ _y : Y, score H f ≤ ∑ y, corr (H y) f := by
    rw [score_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hN]
  obtain ⟨y, -, hy⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨y, hy⟩

/-! ### Circuit constructions -/

variable {V V' : Type}

/-- Replace each input of a source by a constant or by another input. -/
def srcSubst {k : ℕ} (σ : V → ZMod 2 ⊕ V') : Src V k → Src V' k
  | .const c => .const c
  | .input v => Sum.elim Src.const Src.input (σ v)
  | .gate j => .gate j

lemma srcSubst_val {k : ℕ} (σ : V → ZMod 2 ⊕ V') (x : V' → ZMod 2) (y : Fin k → ZMod 2)
    (a : Src V k) : (srcSubst σ a).val x y = a.val (fun v => Sum.elim id x (σ v)) y := by
  cases a with
  | const c => rfl
  | input v =>
    simp only [srcSubst, Src.val]
    cases σ v <;> rfl
  | gate j => rfl

/-- Renumber the gates of a source. -/
def srcLift {k k' : ℕ} (φ : Fin k → Fin k') : Src V k → Src V k'
  | .const c => .const c
  | .input v => .input v
  | .gate j => .gate (φ j)

lemma srcLift_val {k k' : ℕ} (φ : Fin k → Fin k') (x : V → ZMod 2) (y : Fin k' → ZMod 2)
    (a : Src V k) : (srcLift φ a).val x y = a.val x (fun j => y (φ j)) := by
  cases a <;> rfl

/-- Hardwire some inputs of a circuit and add `b` to its output. The size is unchanged. -/
@[reducible] def subst (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) : Acyclic V' where
  size := C.size
  op := C.op
  in₁ := fun g => srcSubst σ (C.in₁ g)
  in₂ := fun g => srcSubst σ (C.in₂ g)
  out := srcSubst σ C.out
  outNeg := C.outNeg + b

lemma subst_gateVal (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) (x : V' → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C.size),
      (subst C σ b).gateVal x ⟨k, hk⟩ = C.gateVal (fun v => Sum.elim id x (σ v)) ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    show C.op ⟨k, hk⟩ ((srcSubst σ (C.in₁ ⟨k, hk⟩)).val x _)
      ((srcSubst σ (C.in₂ ⟨k, hk⟩)).val x _) = _
    rw [srcSubst_val, srcSubst_val]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma subst_eval (C : Acyclic V) (σ : V → ZMod 2 ⊕ V') (b : ZMod 2) (x : V' → ZMod 2) :
    (subst C σ b).eval x = C.eval (fun v => Sum.elim id x (σ v)) + b := by
  show (srcSubst σ C.out).val x ((subst C σ b).gateVal x) + (C.outNeg + b) =
    C.out.val _ (C.gateVal _) + C.outNeg + b
  rw [srcSubst_val, add_assoc]
  congr 2
  funext g
  exact subst_gateVal C σ b x g.val g.isLt

/-- The value of a source of `C`: a constant, an input, or a gate of `C`. -/
def srcVal (C : Acyclic V) (x : V → ZMod 2) (c : Src V C.size) : ZMod 2 :=
  c.val x (C.gateVal x)

/-- The gates of `C₁` followed by the gates of `C₂`. -/
@[reducible] def append (C₁ C₂ : Acyclic V) : Acyclic V where
  size := C₁.size + C₂.size
  op := fun g => if h : g.val < C₁.size then C₁.op ⟨g.val, h⟩
    else C₂.op ⟨g.val - C₁.size, by have := g.isLt; omega⟩
  in₁ := fun g => if h : g.val < C₁.size then C₁.in₁ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val + C₁.size, by
        have hj : j.val < g.val - C₁.size := j.isLt
        show j.val + C₁.size < g.val
        omega⟩)
      (C₂.in₁ ⟨g.val - C₁.size, by have := g.isLt; omega⟩)
  in₂ := fun g => if h : g.val < C₁.size then C₁.in₂ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val + C₁.size, by
        have hj : j.val < g.val - C₁.size := j.isLt
        show j.val + C₁.size < g.val
        omega⟩)
      (C₂.in₂ ⟨g.val - C₁.size, by have := g.isLt; omega⟩)
  out := .const 0
  outNeg := 0

lemma append_gateVal_left (C₁ C₂ : Acyclic V) (x : V → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C₁.size),
      (append C₁ C₂).gateVal x ⟨k, Nat.lt_add_right _ hk⟩ = C₁.gateVal x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (append C₁ C₂).op ⟨k, Nat.lt_add_right _ hk⟩ = C₁.op ⟨k, hk⟩ := dif_pos hk
    have h1 : (append C₁ C₂).in₁ ⟨k, Nat.lt_add_right _ hk⟩ = C₁.in₁ ⟨k, hk⟩ := dif_pos hk
    have h2 : (append C₁ C₂).in₂ ⟨k, Nat.lt_add_right _ hk⟩ = C₁.in₂ ⟨k, hk⟩ := dif_pos hk
    rw [hop, h1, h2]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma append_gateVal_right (C₁ C₂ : Acyclic V) (x : V → ZMod 2) :
    ∀ (g : ℕ) (hg : g < C₁.size + C₂.size) (hge : C₁.size ≤ g),
      (append C₁ C₂).gateVal x ⟨g, hg⟩ = C₂.gateVal x ⟨g - C₁.size, by omega⟩ := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg hge
    have hlt : ¬ g < C₁.size := by omega
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (append C₁ C₂).op ⟨g, hg⟩ = C₂.op ⟨g - C₁.size, by omega⟩ := dif_neg hlt
    have h1 : (append C₁ C₂).in₁ ⟨g, hg⟩ =
        srcLift (fun j => ⟨j.val + C₁.size, by
            have hj : j.val < g - C₁.size := j.isLt
            show j.val + C₁.size < g
            omega⟩)
          (C₂.in₁ ⟨g - C₁.size, by omega⟩) := dif_neg hlt
    have h2 : (append C₁ C₂).in₂ ⟨g, hg⟩ =
        srcLift (fun j => ⟨j.val + C₁.size, by
            have hj : j.val < g - C₁.size := j.isLt
            show j.val + C₁.size < g
            omega⟩)
          (C₂.in₂ ⟨g - C₁.size, by omega⟩) := dif_neg hlt
    rw [hop, h1, h2, srcLift_val, srcLift_val]
    congr 2 <;>
    · funext j
      have hj : j.val < g - C₁.size := j.isLt
      have := ih (j.val + C₁.size) (by omega) (by omega) (by omega)
      simpa using this

lemma append_srcVal_left (C₁ C₂ : Acyclic V) (x : V → ZMod 2) (c : Src V C₁.size) :
    srcVal (append C₁ C₂) x
      (srcLift (fun j => (⟨j.val, Nat.lt_add_right _ j.isLt⟩ : Fin (C₁.size + C₂.size))) c) =
      srcVal C₁ x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  exact append_gateVal_left C₁ C₂ x j.val j.isLt

lemma append_srcVal_right (C₁ C₂ : Acyclic V) (x : V → ZMod 2) (c : Src V C₂.size) :
    srcVal (append C₁ C₂) x
      (srcLift (fun j => (⟨j.val + C₁.size, by have := j.isLt; omega⟩ :
        Fin (C₁.size + C₂.size))) c) = srcVal C₂ x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  have hj := j.isLt
  have := append_gateVal_right C₁ C₂ x (j.val + C₁.size) (by omega) (by omega)
  simpa using this

/-- One more gate, reading two sources of `C`; it is the output. -/
@[reducible] def snoc (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size) : Acyclic V where
  size := C.size + 1
  op := fun g => if h : g.val < C.size then C.op ⟨g.val, h⟩ else op
  in₁ := fun g => if h : g.val < C.size then C.in₁ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val, by have := g.isLt; have := j.isLt; omega⟩) a
  in₂ := fun g => if h : g.val < C.size then C.in₂ ⟨g.val, h⟩
    else srcLift (fun j => ⟨j.val, by have := g.isLt; have := j.isLt; omega⟩) b
  out := .gate ⟨C.size, Nat.lt_succ_self _⟩
  outNeg := 0

lemma snoc_gateVal_old (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) :
    ∀ (k : ℕ) (hk : k < C.size),
      (snoc C op a b).gateVal x ⟨k, Nat.lt_succ_of_lt hk⟩ = C.gateVal x ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [Acyclic.gateVal, Acyclic.gateVal]
    have hop : (snoc C op a b).op ⟨k, Nat.lt_succ_of_lt hk⟩ = C.op ⟨k, hk⟩ := dif_pos hk
    have h1 : (snoc C op a b).in₁ ⟨k, Nat.lt_succ_of_lt hk⟩ = C.in₁ ⟨k, hk⟩ := dif_pos hk
    have h2 : (snoc C op a b).in₂ ⟨k, Nat.lt_succ_of_lt hk⟩ = C.in₂ ⟨k, hk⟩ := dif_pos hk
    rw [hop, h1, h2]
    congr 2 <;> (funext j; exact ih j j.isLt _)

lemma snoc_gateVal_last (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) :
    (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ = op (srcVal C x a) (srcVal C x b) := by
  have hlt : ¬ C.size < C.size := lt_irrefl _
  rw [Acyclic.gateVal]
  have hop : (snoc C op a b).op ⟨C.size, Nat.lt_succ_self _⟩ = op := dif_neg hlt
  have h1 : (snoc C op a b).in₁ ⟨C.size, Nat.lt_succ_self _⟩ =
      srcLift (fun j => ⟨j.val, j.isLt⟩) a := dif_neg hlt
  have h2 : (snoc C op a b).in₂ ⟨C.size, Nat.lt_succ_self _⟩ =
      srcLift (fun j => ⟨j.val, j.isLt⟩) b := dif_neg hlt
  rw [hop, h1, h2, srcLift_val, srcLift_val]
  unfold srcVal
  congr 2 <;> (funext j; exact snoc_gateVal_old C op a b x j.val j.isLt)

lemma snoc_srcVal_old (C : Acyclic V) (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : Src V C.size)
    (x : V → ZMod 2) (c : Src V C.size) :
    srcVal (snoc C op a b) x
      (srcLift (fun j => (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (C.size + 1))) c) =
      srcVal C x c := by
  unfold srcVal
  rw [srcLift_val]
  congr 1
  funext j
  exact snoc_gateVal_old C op a b x j.val j.isLt

/-- `F` is the value of some source of `C`. -/
def Avail (C : Acyclic V) (F : (V → ZMod 2) → ZMod 2) : Prop :=
  ∃ c : Src V C.size, ∀ x, srcVal C x c = F x

lemma avail_out (C : Acyclic V) : Avail C (fun x => srcVal C x C.out) := ⟨C.out, fun _ => rfl⟩

lemma avail_append_left {C₁ : Acyclic V} (C₂ : Acyclic V) {F : (V → ZMod 2) → ZMod 2}
    (h : Avail C₁ F) : Avail (append C₁ C₂) F := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, fun x => (append_srcVal_left C₁ C₂ x c).trans (hc x)⟩

lemma avail_append_right (C₁ : Acyclic V) {C₂ : Acyclic V} {F : (V → ZMod 2) → ZMod 2}
    (h : Avail C₂ F) : Avail (append C₁ C₂) F := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, fun x => (append_srcVal_right C₁ C₂ x c).trans (hc x)⟩

/-- Add one gate computing `op (F₁ x) (F₂ x)` from two available values. -/
lemma exists_gate {C : Acyclic V} {F₁ F₂ : (V → ZMod 2) → ZMod 2} (h₁ : Avail C F₁)
    (h₂ : Avail C F₂) (op : ZMod 2 → ZMod 2 → ZMod 2) :
    ∃ C' : Acyclic V, C'.size = C.size + 1 ∧ (∀ F, Avail C F → Avail C' F) ∧
      Avail C' (fun x => op (F₁ x) (F₂ x)) ∧ ∀ x, C'.eval x = op (F₁ x) (F₂ x) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hlast : ∀ x, (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ =
      op (F₁ x) (F₂ x) := fun x => by rw [snoc_gateVal_last, ha, hb]
  refine ⟨snoc C op a b, rfl, ?_, ⟨.gate ⟨C.size, Nat.lt_succ_self _⟩, hlast⟩, ?_⟩
  · rintro F ⟨c, hc⟩
    exact ⟨_, fun x => (snoc_srcVal_old C op a b x c).trans (hc x)⟩
  · intro x
    show (snoc C op a b).gateVal x ⟨C.size, Nat.lt_succ_self _⟩ + 0 = _
    rw [add_zero, hlast]

/-- Hardwire the first block of inputs to `x₀`. -/
def hard0 {n : ℕ} (x₀ : Cube n) : Fin 2 × Fin n → ZMod 2 ⊕ Fin n :=
  fun ji => if ji.1 = 0 then Sum.inl (x₀ ji.2) else Sum.inr ji.2

/-- Hardwire the second block of inputs to `y₀`. -/
def hard1 {n : ℕ} (y₀ : Cube n) : Fin 2 × Fin n → ZMod 2 ⊕ Fin n :=
  fun ji => if ji.1 = 0 then Sum.inr ji.2 else Sum.inl (y₀ ji.2)

lemma hard0_eval {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (x₀ : Cube n) (b : ZMod 2) (y : Cube n) :
    (subst C (hard0 x₀) b).eval y =
      C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2) + b := by
  rw [subst_eval]
  congr 2
  funext ji
  unfold hard0
  split_ifs <;> rfl

lemma hard1_eval {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (y₀ : Cube n) (b : ZMod 2) (x : Cube n) :
    (subst C (hard1 y₀) b).eval x =
      C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2) + b := by
  rw [subst_eval]
  congr 2
  funext ji
  unfold hard1
  split_ifs <;> rfl

lemma exists_hard0_abs {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (f : Cube n → ZMod 2)
    (x₀ : Cube n) : ∃ C' : Circuit n, C'.size = C.size ∧
      |corr (fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2)) f| ≤
        corr C'.eval f := by
  rcases le_total 0
    (corr (fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2)) f)
    with h | h
  · refine ⟨subst C (hard0 x₀) 0, rfl, ?_⟩
    have : (subst C (hard0 x₀) 0).eval =
        fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2) := by
      funext y; rw [hard0_eval, add_zero]
    rw [this, abs_of_nonneg h]
  · refine ⟨subst C (hard0 x₀) 1, rfl, ?_⟩
    have : (subst C (hard0 x₀) 1).eval =
        fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2) + 1 := by
      funext y; rw [hard0_eval]
    rw [this, corr_add_one_left, abs_of_nonpos h]

lemma exists_hard1_abs {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (f : Cube n → ZMod 2)
    (y₀ : Cube n) : ∃ C' : Circuit n, C'.size = C.size ∧
      |corr (fun x : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2)) f| ≤
        corr C'.eval f := by
  rcases le_total 0
    (corr (fun x : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2)) f)
    with h | h
  · refine ⟨subst C (hard1 y₀) 0, rfl, ?_⟩
    have : (subst C (hard1 y₀) 0).eval =
        fun x : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2) := by
      funext x; rw [hard1_eval, add_zero]
    rw [this, abs_of_nonneg h]
  · refine ⟨subst C (hard1 y₀) 1, rfl, ?_⟩
    have : (subst C (hard1 y₀) 1).eval =
        fun x : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y₀ ji.2) + 1 := by
      funext x; rw [hard1_eval]
    rw [this, corr_add_one_left, abs_of_nonpos h]

/-- A circuit without gates computes a constant or a literal, so `C(x, y) = A(x) + B(y)`. -/
lemma sep_of_size_zero {n : ℕ} (C : Acyclic (Fin 2 × Fin n)) (hs : C.size = 0) :
    ∃ A B : Cube n → ZMod 2, ∀ x y : Cube n,
      C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2) = A x + B y := by
  obtain ⟨size, op, in₁, in₂, out, outNeg⟩ := C
  simp only at hs
  subst hs
  cases out with
  | const c =>
    exact ⟨fun _ => c + outNeg, fun _ => 0, fun x y => by simp [Acyclic.eval, Src.val]⟩
  | input v =>
    by_cases hv : v.1 = 0
    · exact ⟨fun x => x v.2 + outNeg, fun _ => 0, fun x y => by
        simp [Acyclic.eval, Src.val, hv]⟩
    · exact ⟨fun _ => outNeg, fun y => y v.2, fun x y => by
        simp [Acyclic.eval, Src.val, hv, add_comm]⟩
  | gate j => exact j.elim0

/-- With no gates, the two-copy correlation is a product of two one-copy correlations, so one
of the two hardwired circuits (possibly complemented) has correlation at least `T ≤ √ε`. -/
lemma size_zero_case {n : ℕ} (f : Cube n → ZMod 2) (C : Acyclic (Fin 2 × Fin n))
    (hs : C.size = 0) (ε T : ℝ) (hTε : T * T ≤ ε)
    (hcorr : ε ≤ corr
      (fun xy : Cube n × Cube n =>
        C.eval (fun ji => if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2))
      (fun xy => f xy.1 + f xy.2)) :
    ∃ C' : Circuit n, C'.size = 0 ∧ T ≤ corr C'.eval f := by
  obtain ⟨A, B, hAB⟩ := sep_of_size_zero C hs
  have hfun : (fun xy : Cube n × Cube n =>
      C.eval (fun ji => if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2)) =
      fun xy => A xy.1 + B xy.2 := funext fun xy => hAB xy.1 xy.2
  rw [hfun, corr_sep] at hcorr
  have hor : T ≤ |corr A f| ∨ T ≤ |corr B f| := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have : corr A f * corr B f < T * T := by
      calc corr A f * corr B f ≤ |corr A f * corr B f| := le_abs_self _
        _ = |corr A f| * |corr B f| := abs_mul _ _
        _ < T * T := mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
    linarith
  rcases hor with h | h
  · obtain ⟨C', hC's, hC'⟩ := exists_hard1_abs C f 0
    have hG : (fun x : Cube n =>
        C.eval (fun ji => if ji.1 = 0 then x ji.2 else (0 : Cube n) ji.2)) =
        fun x => A x + B 0 := funext fun x => hAB x 0
    rw [hG, abs_corr_add_const] at hC'
    exact ⟨C', hC's.trans hs, h.trans hC'⟩
  · obtain ⟨C', hC's, hC'⟩ := exists_hard0_abs C f 0
    have hG : (fun y : Cube n =>
        C.eval (fun ji => if ji.1 = 0 then (0 : Cube n) ji.2 else y ji.2)) =
        fun y => B y + A 0 := funext fun y => (hAB 0 y).trans (add_comm _ _)
    rw [hG, abs_corr_add_const] at hC'
    exact ⟨C', hC's.trans hs, h.trans hC'⟩

/-! ### Extending a circuit gate by gate -/

/-- `C'` extends `C` by at most `g` gates: everything available in `C` stays available. -/
def Ext (C C' : Acyclic V) (g : ℕ) : Prop :=
  C'.size ≤ C.size + g ∧ ∀ F, Avail C F → Avail C' F

lemma Ext.refl (C : Acyclic V) : Ext C C 0 := ⟨le_refl _, fun _ h => h⟩

lemma Ext.trans {C₁ C₂ C₃ : Acyclic V} {g₁ g₂ : ℕ} (h₁ : Ext C₁ C₂ g₁) (h₂ : Ext C₂ C₃ g₂) :
    Ext C₁ C₃ (g₁ + g₂) :=
  ⟨by have := h₁.1; have := h₂.1; omega, fun F h => h₂.2 F (h₁.2 F h)⟩

lemma Ext.mono {C C' : Acyclic V} {g g' : ℕ} (h : Ext C C' g) (hg : g ≤ g') : Ext C C' g' :=
  ⟨by have := h.1; omega, h.2⟩

lemma avail_const (C : Acyclic V) (c : ZMod 2) : Avail C (fun _ => c) :=
  ⟨.const c, fun _ => rfl⟩

lemma ext_gate {C : Acyclic V} {F₁ F₂ : (V → ZMod 2) → ZMod 2} (h₁ : Avail C F₁)
    (h₂ : Avail C F₂) (op : ZMod 2 → ZMod 2 → ZMod 2) :
    ∃ C' : Acyclic V, Ext C C' 1 ∧ Avail C' (fun x => op (F₁ x) (F₂ x)) ∧
      ∀ x, C'.eval x = op (F₁ x) (F₂ x) := by
  obtain ⟨C', hs, hold, hnew, hev⟩ := exists_gate h₁ h₂ op
  exact ⟨C', ⟨hs.le, hold⟩, hnew, hev⟩

/-- A full adder: five gates compute the sum bit and the carry bit of three bits. -/
lemma ext_full_adder {C : Acyclic V} {a b c : (V → ZMod 2) → ZMod 2} (ha : Avail C a)
    (hb : Avail C b) (hc : Avail C c) :
    ∃ C' : Acyclic V, Ext C C' 5 ∧ Avail C' (fun x => a x + b x + c x) ∧
      Avail C' (fun x => maj (a x) (b x) (c x)) := by
  obtain ⟨C₁, e₁, h1, -⟩ := ext_gate ha hb (fun u v => u + v)
  obtain ⟨C₂, e₂, h2, -⟩ := ext_gate (e₁.2 _ ha) (e₁.2 _ hc) (fun u v => u + v)
  obtain ⟨C₃, e₃, h3, -⟩ := ext_gate (e₂.2 _ h1) h2 (fun u v => u * v)
  obtain ⟨C₄, e₄, h4, -⟩ := ext_gate (e₃.2 _ (e₂.2 _ (e₁.2 _ ha))) h3 (fun u v => u + v)
  obtain ⟨C₅, e₅, h5, -⟩ := ext_gate (e₄.2 _ (e₃.2 _ (e₂.2 _ h1)))
    (e₄.2 _ (e₃.2 _ (e₂.2 _ (e₁.2 _ hc)))) (fun u v => u + v)
  exact ⟨C₅, ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅), h5, e₅.2 _ h4⟩

/-- The number whose binary digits are the values of the functions in `L`, least significant
digit first. -/
def nval : List ((V → ZMod 2) → ZMod 2) → (V → ZMod 2) → ℕ
  | [], _ => 0
  | b :: L, x => (b x).val + 2 * nval L x

lemma val_add3 (a b c : ZMod 2) :
    a.val + b.val + c.val = (a + b + c).val + 2 * (maj a b c).val := by
  revert a b c; decide

/-- A ripple-carry adder: `5ℓ` gates add two `ℓ`-digit numbers and a carry. -/
lemma ext_adder : ∀ (A B : List ((V → ZMod 2) → ZMod 2)), A.length = B.length →
    ∀ (C : Acyclic V) (c : (V → ZMod 2) → ZMod 2), (∀ F ∈ A, Avail C F) →
      (∀ F ∈ B, Avail C F) → Avail C c →
        ∃ (C' : Acyclic V) (S : List ((V → ZMod 2) → ZMod 2)), Ext C C' (5 * A.length) ∧
          S.length = A.length + 1 ∧ (∀ F ∈ S, Avail C' F) ∧
            ∀ x, nval S x = nval A x + nval B x + (c x).val := by
  intro A
  induction A with
  | nil =>
    intro B hlen C c _ _ hc
    have hB : B = [] := List.length_eq_zero_iff.mp hlen.symm
    subst hB
    refine ⟨C, [c], Ext.refl C, rfl, fun F hF => ?_, fun x => by simp [nval]⟩
    rw [List.mem_singleton] at hF
    rw [hF]; exact hc
  | cons a A ih =>
    intro B hlen C c hA hB hc
    cases B with
    | nil => simp at hlen
    | cons b B =>
      have hlen' : A.length = B.length := by simpa using hlen
      obtain ⟨C₁, e₁, hs, hcarry⟩ :=
        ext_full_adder (hA a (by simp)) (hB b (by simp)) hc
      obtain ⟨C₂, S, e₂, hSlen, hS, hval⟩ := ih B hlen' C₁ _
        (fun F hF => e₁.2 F (hA F (List.mem_cons_of_mem _ hF)))
        (fun F hF => e₁.2 F (hB F (List.mem_cons_of_mem _ hF))) hcarry
      refine ⟨C₂, (fun x => a x + b x + c x) :: S, ?_, ?_, ?_, ?_⟩
      · exact (e₁.trans e₂).mono (by rw [List.length_cons]; omega)
      · rw [List.length_cons, List.length_cons, hSlen]
      · intro F hF
        rcases List.mem_cons.mp hF with rfl | hF
        · exact e₂.2 _ hs
        · exact hS F hF
      · intro x
        have h3 := val_add3 (a x) (b x) (c x)
        simp only [nval, hval x]
        omega

/-- The number of gates used to count `2^j` bits. -/
def addCost : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * addCost j + 5 * (j + 1)

lemma addCost_le (j : ℕ) : addCost j + 5 * j + 10 ≤ 10 * 2 ^ j := by
  induction j with
  | zero => simp [addCost]
  | succ j ih =>
    simp only [addCost]
    rw [pow_succ]
    omega

/-- Counting: at most `10 · 2^j` gates compute the binary digits of the number of ones among
`2^j` available bits (count the two halves, then add). -/
lemma ext_count : ∀ (j : ℕ) (Z : List ((V → ZMod 2) → ZMod 2)), Z.length = 2 ^ j →
    ∀ (C : Acyclic V), (∀ F ∈ Z, Avail C F) →
      ∃ (C' : Acyclic V) (N : List ((V → ZMod 2) → ZMod 2)), Ext C C' (addCost j) ∧
        N.length = j + 1 ∧ (∀ F ∈ N, Avail C' F) ∧
          ∀ x, nval N x = (Z.map fun F => (F x).val).sum := by
  intro j
  induction j with
  | zero =>
    intro Z hlen C hZ
    obtain ⟨z, rfl⟩ : ∃ z, Z = [z] := List.length_eq_one_iff.mp (by simpa using hlen)
    exact ⟨C, [z], Ext.refl C, rfl, hZ, fun x => by simp [nval]⟩
  | succ j ih =>
    intro Z hlen C hZ
    have hlen1 : (Z.take (2 ^ j)).length = 2 ^ j := by
      rw [List.length_take, hlen, pow_succ]; omega
    have hlen2 : (Z.drop (2 ^ j)).length = 2 ^ j := by
      rw [List.length_drop, hlen, pow_succ]; omega
    obtain ⟨C₁, N₁, e₁, hN₁len, hN₁, hv₁⟩ := ih (Z.take (2 ^ j)) hlen1 C
      (fun F hF => hZ F (List.mem_of_mem_take hF))
    obtain ⟨C₂, N₂, e₂, hN₂len, hN₂, hv₂⟩ := ih (Z.drop (2 ^ j)) hlen2 C₁
      (fun F hF => e₁.2 F (hZ F (List.mem_of_mem_drop hF)))
    obtain ⟨C₃, S, e₃, hSlen, hS, hv⟩ := ext_adder N₁ N₂ (by rw [hN₁len, hN₂len]) C₂
      (fun _ => 0) (fun F hF => e₂.2 F (hN₁ F hF)) hN₂ (avail_const C₂ 0)
    refine ⟨C₃, S, ?_, ?_, hS, fun x => ?_⟩
    · exact ((e₁.trans e₂).trans e₃).mono (by simp only [addCost, hN₁len]; omega)
    · rw [hSlen, hN₁len]
    · rw [hv x, hv₁ x, hv₂ x]
      conv_rhs => rw [← List.take_append_drop (2 ^ j) Z]
      simp

/-- "At least `θ`", digit by digit from the least significant one: `g` says whether the digits
read so far are at least the corresponding digits of `θ`. -/
def cmpF : List ((V → ZMod 2) → ZMod 2) → ℕ → ((V → ZMod 2) → ZMod 2) → (V → ZMod 2) → ZMod 2
  | [], _, g => g
  | b :: L, θ, g =>
    cmpF L (θ / 2) (fun x => if θ % 2 = 0 then b x + g x + b x * g x else b x * g x)

lemma cmpF_eq : ∀ (L : List ((V → ZMod 2) → ZMod 2)) (θ : ℕ) (g : (V → ZMod 2) → ZMod 2)
    (x : V → ZMod 2), θ < 2 ^ L.length →
      (cmpF L θ g x = 1 ↔ θ < nval L x ∨ (nval L x = θ ∧ g x = 1)) := by
  intro L
  induction L with
  | nil =>
    intro θ g x hθ
    have h0 : θ = 0 := by simpa using hθ
    subst h0
    simp [cmpF, nval]
  | cons b L ih =>
    intro θ g x hθ
    have hθ' : θ / 2 < 2 ^ L.length := by
      rw [List.length_cons, pow_succ] at hθ; omega
    have hb1 : (b x).val = 0 ∨ (b x).val = 1 := by
      rcases zmod2_cases (b x) with h | h <;> simp [h, ZMod.val_one]
    show cmpF L (θ / 2) _ x = 1 ↔ _
    rw [ih _ _ x hθ']
    simp only [nval]
    rcases zmod2_cases (b x) with hb | hb <;> rcases zmod2_cases (g x) with hg | hg <;>
      rcases Nat.mod_two_eq_zero_or_one θ with hr | hr <;>
      simp [hb, hg, hr, ZMod.val_one, one_add_one] <;> omega

/-- One gate per digit computes the comparison with the constant `θ`. -/
lemma ext_cmp : ∀ (L : List ((V → ZMod 2) → ZMod 2)) (θ : ℕ) (C : Acyclic V)
    (g : (V → ZMod 2) → ZMod 2), (∀ F ∈ L, Avail C F) → Avail C g →
      ∃ C' : Acyclic V, Ext C C' L.length ∧ Avail C' (cmpF L θ g) := by
  intro L
  induction L with
  | nil =>
    intro θ C g _ hg
    exact ⟨C, Ext.refl C, hg⟩
  | cons b L ih =>
    intro θ C g hL hg
    obtain ⟨C₁, e₁, h1, -⟩ := ext_gate (hL b (by simp)) hg
      (fun u v => if θ % 2 = 0 then u + v + u * v else u * v)
    obtain ⟨C₂, e₂, h2⟩ := ih (θ / 2) C₁ _
      (fun F hF => e₁.2 F (hL F (List.mem_cons_of_mem _ hF))) h1
    exact ⟨C₂, (e₁.trans e₂).mono (by rw [List.length_cons]; omega), h2⟩

/-- The circuit without gates. -/
def emptyCircuit (V : Type) : Acyclic V where
  size := 0
  op := fun g => g.elim0
  in₁ := fun g => g.elim0
  in₂ := fun g => g.elim0
  out := .const 0
  outNeg := 0

/-- Several circuits side by side. -/
lemma exists_all_avail : ∀ (L : List ((V → ZMod 2) → ZMod 2)) (S : ℕ),
    (∀ F ∈ L, ∃ D : Acyclic V, D.size ≤ S ∧ Avail D F) →
      ∃ C : Acyclic V, C.size ≤ L.length * S ∧ ∀ F ∈ L, Avail C F := by
  intro L S
  induction L with
  | nil =>
    intro _
    exact ⟨emptyCircuit V, by simp [emptyCircuit], fun F hF => by simp at hF⟩
  | cons F₀ L ih =>
    intro h
    obtain ⟨D, hD, hF₀⟩ := h F₀ (by simp)
    obtain ⟨C, hC, hL⟩ := ih (fun F hF => h F (List.mem_cons_of_mem _ hF))
    refine ⟨append D C, ?_, fun F hF => ?_⟩
    · show D.size + C.size ≤ (F₀ :: L).length * S
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rcases List.mem_cons.mp hF with rfl | hF
      · exact avail_append_left C hF₀
      · exact avail_append_right D (hL F hF)

/-- One more gate makes the output of a circuit (with its complementation) available. -/
lemma exists_avail_eval (D : Acyclic V) :
    ∃ D' : Acyclic V, D'.size ≤ D.size + 1 ∧ Avail D' (fun x => D.eval x) := by
  obtain ⟨D', hs, -, hnew, -⟩ := exists_gate (avail_out D) (avail_out D) (fun u _ => u + D.outNeg)
  exact ⟨D', hs.le, hnew⟩

/-- **Threshold circuits of linear size.** If each of the `2^j` functions in `Z` has a circuit
with at most `S` gates, then "at least `θ` of them are `1`" has a circuit with at most
`2^j (S + 11)` gates. -/
lemma exists_threshold (j : ℕ) (Z : List ((V → ZMod 2) → ZMod 2)) (hlen : Z.length = 2 ^ j)
    (S : ℕ) (hZ : ∀ F ∈ Z, ∃ D : Acyclic V, D.size ≤ S ∧ D.eval = F) (θ : ℕ)
    (hθ : θ < 2 ^ (j + 1)) :
    ∃ C' : Acyclic V, C'.size ≤ 2 ^ j * (S + 11) ∧
      ∀ x, C'.eval x = if θ ≤ (Z.map fun F => (F x).val).sum then 1 else 0 := by
  obtain ⟨C₀, hC₀, hav⟩ := exists_all_avail Z (S + 1) (fun F hF => by
    obtain ⟨D, hD, rfl⟩ := hZ F hF
    obtain ⟨D', hD', hav⟩ := exists_avail_eval D
    exact ⟨D', by omega, hav⟩)
  obtain ⟨C₁, N, e₁, hNlen, hN, hval⟩ := ext_count j Z hlen C₀ hav
  obtain ⟨C₂, e₂, hcmp⟩ := ext_cmp N θ C₁ (fun _ => 1) hN (avail_const C₁ 1)
  obtain ⟨C₃, e₃, -, hev⟩ := ext_gate hcmp hcmp (fun u _ => u)
  refine ⟨C₃, ?_, fun x => ?_⟩
  · have h1 := e₁.1
    have h2 := e₂.1
    have h3 := e₃.1
    have h4 := addCost_le j
    rw [hlen] at hC₀
    rw [hNlen] at h2
    have h5 : 2 ^ j * (S + 11) = 2 ^ j * (S + 1) + 10 * 2 ^ j := by ring
    omega
  · rw [hev]
    have hiff := cmpF_eq N θ (fun _ => 1) x (by rw [hNlen]; exact hθ)
    rw [hval x] at hiff
    by_cases hle : θ ≤ (Z.map fun F => (F x).val).sum
    · rw [if_pos hle]
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact hiff.mpr (Or.inl h)
      · exact hiff.mpr (Or.inr ⟨h.symm, rfl⟩)
    · rw [if_neg hle]
      rcases zmod2_cases (cmpF N θ (fun _ => 1) x) with h0 | h1
      · exact h0
      · rcases hiff.mp h1 with h | ⟨h, -⟩ <;> omega

/-! ### Independent samples: exponential moments and tails -/

/-- `∑ exp(λ(X - μ)) ≤ N exp(4λ²)` for `|X - μ| ≤ 2` with mean `μ` and `0 ≤ λ ≤ 1/2`. -/
lemma sum_exp_le {Y : Type} [Fintype Y] (X : Y → ℝ) (μ : ℝ)
    (hμ : ∑ y, X y = Fintype.card Y * μ) (hX : ∀ y, |X y - μ| ≤ 2) (lam : ℝ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1 / 2) :
    ∑ y, Real.exp (lam * (X y - μ)) ≤ Fintype.card Y * Real.exp (4 * lam ^ 2) := by
  have hpt : ∀ y, Real.exp (lam * (X y - μ)) ≤ 1 + lam * (X y - μ) + 4 * lam ^ 2 := by
    intro y
    have hXy := hX y
    have habs : |lam * (X y - μ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hl0]
      nlinarith [abs_nonneg (X y - μ)]
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have h3 : (X y - μ) ^ 2 ≤ 4 := by
      have := abs_le.mp hXy
      nlinarith
    have h2 : (lam * (X y - μ)) ^ 2 ≤ 4 * lam ^ 2 := by
      have : (lam * (X y - μ)) ^ 2 = lam ^ 2 * (X y - μ) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg lam]
    linarith
  have hsum : ∑ y, (1 + lam * (X y - μ) + 4 * lam ^ 2) =
      Fintype.card Y * (1 + 4 * lam ^ 2) := by
    have h0 : ∑ y, (X y - μ) = 0 := by
      rw [Finset.sum_sub_distrib, hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  calc ∑ y, Real.exp (lam * (X y - μ)) ≤ ∑ y, (1 + lam * (X y - μ) + 4 * lam ^ 2) :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = Fintype.card Y * (1 + 4 * lam ^ 2) := hsum
    _ ≤ Fintype.card Y * Real.exp (4 * lam ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith [Real.add_one_le_exp (4 * lam ^ 2)]

/-- Independence: a sum over `k`-tuples of a product over the coordinates factors. -/
lemma sum_pi_prod {Y : Type} [Fintype Y] (k : ℕ) (w : Y → ℝ) :
    ∑ ys : Fin k → Y, ∏ i, w (ys i) = (∑ y, w y) ^ k := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Y)) (fun _ y => w y)
  rw [Fintype.piFinset_univ] at h
  rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The marginal of one coordinate of a uniform `k`-tuple is uniform. -/
lemma sum_pi_coord {Y : Type} [Fintype Y] [Nonempty Y] {k : ℕ} (i : Fin k) (g : Y → ℝ) :
    (Fintype.card (Fin k → Y) : ℝ)⁻¹ * ∑ ys : Fin k → Y, g (ys i) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ y, g y := by
  classical
  have h1 : ∑ ys : Fin k → Y, g (ys i) = ∑ p : Y × ({j : Fin k // j ≠ i} → Y), g p.1 :=
    Fintype.sum_equiv (Equiv.funSplitAt i Y) _ _ (fun ys => rfl)
  have h2 : Fintype.card (Fin k → Y) =
      Fintype.card Y * Fintype.card ({j : Fin k // j ≠ i} → Y) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.funSplitAt i Y)
  have hR : (Fintype.card ({j : Fin k // j ≠ i} → Y) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [← Finset.mul_sum]
  field_simp

/-- A Chernoff bound for the sum of `k` independent samples of `X - μ`. -/
lemma tail_bound {Y : Type} [Fintype Y] (X : Y → ℝ) (μ : ℝ)
    (hμ : ∑ y, X y = Fintype.card Y * μ) (hX : ∀ y, |X y - μ| ≤ 2) (k : ℕ) (a lam : ℝ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1 / 2) :
    ((Finset.univ.filter fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)).card : ℝ) ≤
      (Fintype.card Y : ℝ) ^ k * Real.exp (-(lam * a) + 4 * k * lam ^ 2) := by
  have h1 : ((Finset.univ.filter fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)).card : ℝ) ≤
      ∑ ys : Fin k → Y, Real.exp (lam * (∑ i, (X (ys i) - μ) - a)) := by
    calc ((Finset.univ.filter fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)).card : ℝ)
        = ∑ ys ∈ Finset.univ.filter (fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)),
            (1 : ℝ) := by simp
      _ ≤ ∑ ys ∈ Finset.univ.filter (fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)),
            Real.exp (lam * (∑ i, (X (ys i) - μ) - a)) := by
          refine Finset.sum_le_sum fun ys hys => ?_
          have hys' := (Finset.mem_filter.mp hys).2
          exact Real.one_le_exp (mul_nonneg hl0 (by linarith))
      _ ≤ ∑ ys : Fin k → Y, Real.exp (lam * (∑ i, (X (ys i) - μ) - a)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h2 : ∀ ys : Fin k → Y, Real.exp (lam * (∑ i, (X (ys i) - μ) - a)) =
      Real.exp (-(lam * a)) * ∏ i, Real.exp (lam * (X (ys i) - μ)) := by
    intro ys
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [← Finset.mul_sum]; ring
  have h3 := sum_exp_le X μ hμ hX lam hl0 hl1
  have h4 : -(lam * a) + 4 * k * lam ^ 2 = -(lam * a) + (k : ℝ) * (4 * lam ^ 2) := by ring
  calc ((Finset.univ.filter fun ys : Fin k → Y => a ≤ ∑ i, (X (ys i) - μ)).card : ℝ)
      ≤ ∑ ys : Fin k → Y, Real.exp (lam * (∑ i, (X (ys i) - μ) - a)) := h1
    _ = Real.exp (-(lam * a)) * (∑ y, Real.exp (lam * (X y - μ))) ^ k := by
        simp only [h2]
        rw [← Finset.mul_sum, sum_pi_prod k (fun y => Real.exp (lam * (X y - μ)))]
    _ ≤ Real.exp (-(lam * a)) * ((Fintype.card Y : ℝ) * Real.exp (4 * lam ^ 2)) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h3 k
    _ = (Fintype.card Y : ℝ) ^ k * Real.exp (-(lam * a) + 4 * k * lam ^ 2) := by
        rw [h4, Real.exp_add, mul_pow, Real.exp_nat_mul]
        ring

/-! ### The randomized threshold -/

lemma sgn_eq (a : ZMod 2) : sgn a = 1 - 2 * (a.val : ℝ) := by
  rcases zmod2_cases a with rfl | rfl
  · rw [sgn_zero]; simp
  · rw [sgn_one, ZMod.val_one]; norm_num

/-- `1` when the count is at least the threshold. -/
def thr (θ c : ℕ) : ZMod 2 := if θ ≤ c then 1 else 0

/-- The number of members `H (ys i)` that take the value `1` at `x`. -/
def cnt {α Y : Type} {k : ℕ} (H : Y → α → ZMod 2) (ys : Fin k → Y) (x : α) : ℕ :=
  ∑ i, (H (ys i) x).val

/-- The family of thresholds of `k` members of `H`, with the `m` thresholds `θ₀ + 1, …, θ₀ + m`. -/
def thrFam {α Y : Type} (k m θ₀ : ℕ) (H : Y → α → ZMod 2) : (Fin k → Y) × Fin m → α → ZMod 2 :=
  fun w x => thr (θ₀ + 1 + w.2.val) (cnt H w.1 x)

lemma cnt_le {α Y : Type} {k : ℕ} (H : Y → α → ZMod 2) (ys : Fin k → Y) (x : α) :
    cnt H ys x ≤ k := by
  unfold cnt
  calc ∑ i, (H (ys i) x).val ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by
        have := ZMod.val_lt (H (ys i) x); omega
    _ = k := by simp

lemma sum_sgn_eq {α Y : Type} {k : ℕ} (H : Y → α → ZMod 2) (ys : Fin k → Y) (x : α) :
    ∑ i, sgn (H (ys i) x) = (k : ℝ) - 2 * (cnt H ys x : ℝ) := by
  unfold cnt
  simp only [sgn_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  push_cast
  ring

lemma sum_range_thr (c m : ℕ) :
    ∑ θ ∈ Finset.range m, (if θ < c then (-1 : ℝ) else 1) = (m : ℝ) - 2 * ((min c m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : m < c
    · rw [if_pos h, min_eq_right (by omega : m ≤ c), min_eq_right (by omega : m + 1 ≤ c)]
      push_cast; ring
    · rw [if_neg h, min_eq_left (by omega : c ≤ m), min_eq_left (by omega : c ≤ m + 1)]
      push_cast; ring

/-- Averaging the sign of the threshold over the `m` thresholds. -/
lemma sum_thr (θ₀ m c : ℕ) :
    ∑ θ : Fin m, sgn (thr (θ₀ + 1 + θ.val) c) = (m : ℝ) - 2 * ((min (c - θ₀) m : ℕ) : ℝ) := by
  rw [← sum_range_thr (c - θ₀) m,
    ← Fin.sum_univ_eq_sum_range (fun θ => if θ < c - θ₀ then (-1 : ℝ) else 1) m]
  refine Finset.sum_congr rfl fun θ _ => ?_
  unfold thr
  by_cases h : θ₀ + 1 + θ.val ≤ c
  · rw [if_pos h, if_pos (by omega), sgn_one]
  · rw [if_neg h, if_neg (by omega), sgn_zero]

/-- The average over the thresholds is exactly the sum of the signs `k - 2c` when the count `c`
lies in the window `[θ₀, θ₀ + m]`, and differs from it by at most `k` otherwise. -/
lemma thr_avg_err (θ₀ m c : ℕ) (hc : c ≤ m + 2 * θ₀) :
    |((m : ℝ) - 2 * ((min (c - θ₀) m : ℕ) : ℝ)) - (((m + 2 * θ₀ : ℕ) : ℝ) - 2 * (c : ℝ))| ≤
      ((m + 2 * θ₀ : ℕ) : ℝ) * (if ¬ (θ₀ ≤ c ∧ c ≤ θ₀ + m) then 1 else 0) := by
  have hcR : (c : ℝ) ≤ m + 2 * θ₀ := by exact_mod_cast hc
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ θ₀ := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases h : θ₀ ≤ c ∧ c ≤ θ₀ + m
  · rw [if_neg (not_not.mpr h), min_eq_left (by omega : c - θ₀ ≤ m), Nat.cast_sub h.1]
    push_cast
    rw [show (m : ℝ) - 2 * ((c : ℝ) - θ₀) - ((m : ℝ) + 2 * θ₀ - 2 * c) = 0 by ring]
    simp
  · rw [if_pos h, mul_one]
    by_cases h1 : θ₀ ≤ c
    · have h2 : θ₀ + m < c := by
        by_contra hcon
        exact h ⟨h1, by omega⟩
      have h2R : (θ₀ : ℝ) + m ≤ c := by exact_mod_cast h2.le
      rw [min_eq_right (by omega : m ≤ c - θ₀), abs_le]
      push_cast
      constructor <;> linarith
    · have h1R : (c : ℝ) ≤ θ₀ := by exact_mod_cast (by omega : c ≤ θ₀)
      rw [show c - θ₀ = 0 by omega, Nat.zero_min, abs_le]
      push_cast
      constructor <;> linarith

/-- The pointwise average of the threshold family is `(k / m)` times that of `H`, up to the
probability that the count leaves the window. -/
lemma pavg_thrFam_sub_le {α Y : Type} [Fintype Y] [Nonempty Y] (H : Y → α → ZMod 2)
    (k m θ₀ : ℕ) (hk : k = m + 2 * θ₀) (hm : 0 < m) (a₀ lam : ℝ) (x : α)
    (ha₀ : |pavg H x| ≤ a₀) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1 / 2) :
    |pavg (thrFam k m θ₀ H) x - (k : ℝ) / m * pavg H x| ≤
      (k : ℝ) / m * (2 * Real.exp (-(lam * (m - k * a₀)) + 4 * k * lam ^ 2)) := by
  classical
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkR : (k : ℝ) = m + 2 * θ₀ := by rw [hk]; push_cast; ring
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (Fintype.card Y : ℝ) ^ k := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ pow_pos hY k
  have hcardN : (Fintype.card (Fin k → Y) : ℝ) = N := by
    rw [hNdef, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(lam * (m - k * a₀)) + 4 * k * lam ^ 2) := ⟨_, rfl⟩
  rw [← hE]
  have hμ1 : ∑ y, sgn (H y x) = Fintype.card Y * pavg H x := by
    unfold pavg; field_simp
  -- the average over the thresholds, then over the tuples
  have hA : pavg (thrFam k m θ₀ H) x = (N * m)⁻¹ * ∑ ys : Fin k → Y,
      ((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) := by
    unfold pavg
    rw [Fintype.card_prod, Fintype.sum_prod_type, Nat.cast_mul, hcardN, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun ys _ => ?_
    exact sum_thr θ₀ m (cnt H ys x)
  -- the sum of the signs has mean `k · pavg`
  have hB : (k : ℝ) / m * pavg H x = (N * m)⁻¹ * ∑ ys : Fin k → Y,
      ((k : ℝ) - 2 * (cnt H ys x : ℝ)) := by
    have h1 : ∀ i : Fin k, ∑ ys : Fin k → Y, sgn (H (ys i) x) = N * pavg H x := by
      intro i
      have h := sum_pi_coord i (fun y => sgn (H y x))
      rw [hcardN] at h
      have h' : N⁻¹ * ∑ ys : Fin k → Y, sgn (H (ys i) x) = pavg H x := h
      rw [← h']; field_simp
    have h2 : ∑ ys : Fin k → Y, ((k : ℝ) - 2 * (cnt H ys x : ℝ)) =
        ∑ i : Fin k, ∑ ys : Fin k → Y, sgn (H (ys i) x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ys _ => (sum_sgn_eq H ys x).symm
    rw [h2, Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hdiff : pavg (thrFam k m θ₀ H) x - (k : ℝ) / m * pavg H x =
      (N * m)⁻¹ * ∑ ys : Fin k → Y, (((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) -
        ((k : ℝ) - 2 * (cnt H ys x : ℝ))) := by
    rw [hA, hB, ← mul_sub, ← Finset.sum_sub_distrib]
  -- the tuples whose count leaves the window
  have hsum : |∑ ys : Fin k → Y, (((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) -
      ((k : ℝ) - 2 * (cnt H ys x : ℝ)))| ≤ (k : ℝ) *
      ((Finset.univ.filter fun ys : Fin k → Y =>
        ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m)).card : ℝ) := by
    calc |∑ ys : Fin k → Y, (((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) -
          ((k : ℝ) - 2 * (cnt H ys x : ℝ)))|
        ≤ ∑ ys : Fin k → Y, |((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) -
          ((k : ℝ) - 2 * (cnt H ys x : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ys : Fin k → Y, (k : ℝ) *
            (if ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m) then 1 else 0) := by
          refine Finset.sum_le_sum fun ys _ => ?_
          have h := thr_avg_err θ₀ m (cnt H ys x) (by rw [← hk]; exact cnt_le H ys x)
          rw [← hk] at h
          exact h
      _ = (k : ℝ) * ((Finset.univ.filter fun ys : Fin k → Y =>
            ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
  have hX1 : ∀ y, |sgn (H y x) - pavg H x| ≤ 2 := fun y => by
    have h1 := abs_sgn (H y x)
    have h2 := abs_pavg_le_one H x
    calc |sgn (H y x) - pavg H x| ≤ |sgn (H y x)| + |pavg H x| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hX2 : ∀ y, |(-sgn (H y x)) - (-pavg H x)| ≤ 2 := fun y => by
    rw [show -sgn (H y x) - -pavg H x = -(sgn (H y x) - pavg H x) by ring, abs_neg]
    exact hX1 y
  have hμ2 : ∑ y, -sgn (H y x) = Fintype.card Y * (-pavg H x) := by
    rw [Finset.sum_neg_distrib, hμ1]; ring
  have t1 := tail_bound (fun y => sgn (H y x)) (pavg H x) hμ1 hX1 k (m - k * a₀) lam hl0 hl1
  have t2 := tail_bound (fun y => -sgn (H y x)) (-pavg H x) hμ2 hX2 k (m - k * a₀) lam hl0 hl1
  rw [← hNdef, ← hE] at t1 t2
  have hsub : (Finset.univ.filter fun ys : Fin k → Y =>
      ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m)) ⊆
      (Finset.univ.filter fun ys : Fin k → Y =>
        (m : ℝ) - k * a₀ ≤ ∑ i, (sgn (H (ys i) x) - pavg H x)) ∪
      (Finset.univ.filter fun ys : Fin k → Y =>
        (m : ℝ) - k * a₀ ≤ ∑ i, (-sgn (H (ys i) x) - -pavg H x)) := by
    intro ys hys
    have hb := (Finset.mem_filter.mp hys).2
    have hS := sum_sgn_eq H ys x
    have hμa := abs_le.mp ha₀
    have hlo : -(k * a₀) ≤ k * pavg H x := by nlinarith [hμa.1]
    have hhi : k * pavg H x ≤ k * a₀ := by nlinarith [hμa.2]
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : θ₀ ≤ cnt H ys x
    · have h2 : θ₀ + m < cnt H ys x := by
        by_contra hcon
        exact hb ⟨h1, by omega⟩
      have h2R : (θ₀ : ℝ) + m ≤ cnt H ys x := by exact_mod_cast h2.le
      right
      refine ⟨Finset.mem_univ _, ?_⟩
      have e : ∑ i : Fin k, (-sgn (H (ys i) x) - -pavg H x) =
          -(∑ i : Fin k, sgn (H (ys i) x)) + k * pavg H x := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [e, hS]
      linarith
    · have h1R : (cnt H ys x : ℝ) ≤ θ₀ := by exact_mod_cast (by omega : cnt H ys x ≤ θ₀)
      left
      refine ⟨Finset.mem_univ _, ?_⟩
      have e : ∑ i : Fin k, (sgn (H (ys i) x) - pavg H x) =
          ∑ i : Fin k, sgn (H (ys i) x) - k * pavg H x := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [e, hS]
      linarith
  have hbad : ((Finset.univ.filter fun ys : Fin k → Y =>
      ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m)).card : ℝ) ≤ 2 * (N * E) := by
    have h1 : ((Finset.univ.filter fun ys : Fin k → Y =>
        ¬ (θ₀ ≤ cnt H ys x ∧ cnt H ys x ≤ θ₀ + m)).card : ℝ) ≤
        ((Finset.univ.filter fun ys : Fin k → Y =>
          (m : ℝ) - k * a₀ ≤ ∑ i, (sgn (H (ys i) x) - pavg H x)).card : ℝ) +
        ((Finset.univ.filter fun ys : Fin k → Y =>
          (m : ℝ) - k * a₀ ≤ ∑ i, (-sgn (H (ys i) x) - -pavg H x)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hN hmR))]
  calc (N * m)⁻¹ * |∑ ys : Fin k → Y, (((m : ℝ) - 2 * ((min (cnt H ys x - θ₀) m : ℕ) : ℝ)) -
        ((k : ℝ) - 2 * (cnt H ys x : ℝ)))|
      ≤ (N * m)⁻¹ * ((k : ℝ) * (2 * (N * E))) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (mul_pos hN hmR)).le
        exact hsum.trans (mul_le_mul_of_nonneg_left hbad hk0)
    _ = (k : ℝ) / m * (2 * E) := by field_simp

/-- **The randomized threshold amplifies linearly.** -/
lemma score_thrFam_ge {α Y : Type} [Fintype α] [Nonempty α] [Fintype Y] [Nonempty Y]
    (H : Y → α → ZMod 2) (f : α → ZMod 2) (k m θ₀ : ℕ) (hk : k = m + 2 * θ₀) (hm : 0 < m)
    (a₀ lam : ℝ) (ha₀ : ∀ x, |pavg H x| ≤ a₀) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1 / 2) :
    (k : ℝ) / m * (score H f - 2 * Real.exp (-(lam * (m - k * a₀)) + 4 * k * lam ^ 2)) ≤
      score (thrFam k m θ₀ H) f := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(lam * (m - k * a₀)) + 4 * k * lam ^ 2) := ⟨_, rfl⟩
  rw [← hE]
  have hpt : ∀ x, sgn (f x) * ((k : ℝ) / m * pavg H x) - (k : ℝ) / m * (2 * E) ≤
      sgn (f x) * pavg (thrFam k m θ₀ H) x := by
    intro x
    have h := pavg_thrFam_sub_le H k m θ₀ hk hm a₀ lam x (ha₀ x) hl0 hl1
    rw [← hE] at h
    have h' := abs_le.mp h
    rcases zmod2_cases (f x) with h0 | h1
    · rw [h0, sgn_zero]; linarith [h'.1]
    · rw [h1, sgn_one]; linarith [h'.2]
  have e1 : ∑ x, (sgn (f x) * ((k : ℝ) / m * pavg H x) - (k : ℝ) / m * (2 * E)) =
      (k : ℝ) / m * ∑ x, sgn (f x) * pavg H x - Fintype.card α * ((k : ℝ) / m * (2 * E)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  unfold score
  calc (k : ℝ) / m * ((Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * pavg H x - 2 * E)
      = (Fintype.card α : ℝ)⁻¹ *
          ∑ x, (sgn (f x) * ((k : ℝ) / m * pavg H x) - (k : ℝ) / m * (2 * E)) := by
        rw [e1]; field_simp
    _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * pavg (thrFam k m θ₀ H) x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt x) (inv_pos.mpr hN).le

end RevisitXorThm5

open RevisitXorThm5 in
theorem solution :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n s : ℕ) (ε : ℝ) (f : Cube n → ZMod 2)
        (C : AffDisp4n.Acyclic (Fin 2 × Fin n)),
        0 < ε → ε ≤ 1 / 2 → C.size ≤ s →
        3 * ε ^ 2 ≤ corr
          (fun xy : Cube n × Cube n ↦
            C.eval (fun ji ↦ if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2))
          (fun xy ↦ f xy.1 + f xy.2) →
        ∃ C' : AffDisp4n.Circuit n,
          (C'.size : ℝ) ≤ c * (ε⁻¹) ^ 2 * Real.log (1 / ε) * (s : ℝ) ∧
          ε < corr C'.eval f := by
  refine ⟨1920, by norm_num, ?_⟩
  intro n s ε f C hε hε2 hsize hcorr
  simp only [one_div]
  -- `I = 1/ε ≥ 2` and `L = log(1/ε) ≥ log 2`
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ε⁻¹ := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log I := ⟨_, rfl⟩
  rw [← hL]
  have hεI : ε * I = 1 := by rw [hI]; exact mul_inv_cancel₀ hε.ne'
  have hI0 : 0 < I := by rw [hI]; exact inv_pos.mpr hε
  have hI2 : 2 ≤ I := by nlinarith [mul_nonneg (sub_nonneg.mpr hε2) hI0.le]
  have hI4 : 4 ≤ I ^ 2 := by nlinarith
  have hLlo : (0.69 : ℝ) < L := by
    have h1 : Real.log 2 ≤ Real.log I := Real.log_le_log (by norm_num) hI2
    have h2 := Real.log_two_gt_d9
    rw [hL]; linarith
  have hx₀ : 1 ≤ 80 * I ^ 2 * L := by
    have : 4 * L ≤ I ^ 2 * L := mul_le_mul_of_nonneg_right hI4 (by linarith)
    nlinarith
  by_cases hs : s = 0
  · -- no gates: a constant or a literal already works
    subst hs
    have hC0 : C.size = 0 := Nat.le_zero.mp hsize
    obtain ⟨C', hC's, hC'⟩ := size_zero_case f C hC0 (3 * ε ^ 2) (3 / 2 * ε)
      (by nlinarith [sq_nonneg ε]) hcorr
    refine ⟨C', ?_, by linarith⟩
    rw [hC's]
    simp
  · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
    by_cases hex : ∃ x₀ : Cube n, ε <
        |corr (fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2)) f|
    · -- some `C(x₀, ·)` or its complement already has correlation `> ε`
      obtain ⟨x₀, hx₀⟩ := hex
      obtain ⟨C', hC's, hC'⟩ := exists_hard0_abs C f x₀
      refine ⟨C', ?_, hx₀.trans_le hC'⟩
      rw [hC's]
      have hCs : (C.size : ℝ) ≤ s := by exact_mod_cast hsize
      have h1 : (1 : ℝ) ≤ 1920 * I ^ 2 * L := by linarith
      calc (C.size : ℝ) ≤ s := hCs
        _ = 1 * s := (one_mul _).symm
        _ ≤ 1920 * I ^ 2 * L * s := mul_le_mul_of_nonneg_right h1 (by positivity)
    · -- otherwise: the randomized threshold of `k` hardwired copies
      push Not at hex
      -- the number of copies: `k = 2^{j₀+1}` with `80 ε⁻² L < k ≤ 160 ε⁻² L`
      obtain ⟨j₀, hj1, hj2⟩ := exists_nat_pow_near hx₀ (by norm_num : (1 : ℝ) < 2)
      obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = 2 ^ (j₀ + 1) := ⟨_, rfl⟩
      have hkR : (k : ℝ) = 2 ^ (j₀ + 1) := by rw [hkdef]; push_cast; rfl
      have h2j : (0 : ℝ) < 2 ^ j₀ := by positivity
      have hk_lo : 80 * I ^ 2 * L < k := by rw [hkR]; exact hj2
      have hk_hi : (k : ℝ) ≤ 160 * I ^ 2 * L := by rw [hkR, pow_succ]; linarith
      have hk0 : (0 : ℝ) < k := by rw [hkR]; positivity
      have hIε2 : I ^ 2 * ε ^ 2 = 1 := by rw [← mul_pow, mul_comm, hεI, one_pow]
      have hkε2 : 80 * L < k * ε ^ 2 := by
        have h1 := mul_lt_mul_of_pos_right hk_lo (pow_pos hε 2)
        have e : 80 * I ^ 2 * L * ε ^ 2 = 80 * L := by linear_combination (80 * L) * hIε2
        linarith
      have hkε : 4 ≤ k * ε := by
        have e2 : (k : ℝ) * ε = k * ε ^ 2 * I := by
          linear_combination (-((k : ℝ) * ε)) * hεI
        have h1 : (k : ℝ) * ε ^ 2 * 2 ≤ k * ε ^ 2 * I :=
          mul_le_mul_of_nonneg_left hI2 (by positivity)
        rw [e2]; linarith
      -- the window: `m = 2c` thresholds with `c = ⌈kε⌉`, centred at `k/2`
      obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = ⌈(k : ℝ) * ε⌉₊ := ⟨_, rfl⟩
      have hc_lo : (k : ℝ) * ε ≤ c := by rw [hcdef]; exact Nat.le_ceil _
      have hc_hi : (c : ℝ) < k * ε + 1 := by
        rw [hcdef]; exact Nat.ceil_lt_add_one (by positivity)
      have hcK : c ≤ 2 ^ j₀ := by
        rw [hcdef, Nat.ceil_le, hkR, pow_succ]
        push_cast
        nlinarith
      have hc_pos : 0 < c := by rw [hcdef]; exact Nat.ceil_pos.mpr (by positivity)
      have hcR : (0 : ℝ) < c := by exact_mod_cast hc_pos
      have hkm : k = 2 * c + 2 * (2 ^ j₀ - c) := by rw [hkdef, pow_succ]; omega
      have hmR : ((2 * c : ℕ) : ℝ) = 2 * c := by push_cast; ring
      -- the family of hardwired circuits `y ↦ C(·, y) + f(y)`
      obtain ⟨H, hH⟩ : ∃ H : Cube n → Cube n → ZMod 2,
          H = fun y x => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2) + f y :=
        ⟨_, rfl⟩
      have hpavg : ∀ x, |pavg H x| ≤ ε := fun x => by rw [hH]; exact hex x
      have hscore : 3 * ε ^ 2 ≤ score H f := by
        rw [hH]
        exact hcorr.trans (le_of_eq (corr_two_copy
          (fun x y : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2)) f))
      have hcirc : ∀ y, ∃ D : Circuit n, D.size ≤ s ∧ D.eval = H y := fun y => by
        rw [hH]
        exact ⟨subst C (hard1 y) (f y), hsize, funext fun x => hard1_eval C y (f y) x⟩
      -- amplification
      have hamp := score_thrFam_ge H f k (2 * c) (2 ^ j₀ - c) hkm (by omega) ε (ε / 8) hpavg
        (by positivity) (by linarith)
      obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-(ε / 8 * (((2 * c : ℕ) : ℝ) - k * ε)) +
          4 * k * (ε / 8) ^ 2) := ⟨_, rfl⟩
      rw [← hEdef] at hamp
      have hexpL : Real.exp (-(5 * L)) = ε ^ 5 := by
        rw [hL, hI, Real.log_inv,
          show -(5 * -Real.log ε) = ((5 : ℕ) : ℝ) * Real.log ε by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log hε]
      have hE : E ≤ ε ^ 5 := by
        rw [hEdef, ← hexpL]
        apply Real.exp_le_exp.mpr
        rw [hmR]
        nlinarith [mul_le_mul_of_nonneg_left hc_lo (by positivity : (0 : ℝ) ≤ ε / 8)]
      have hε5 : ε ^ 5 ≤ ε ^ 2 / 8 := by
        have h3 : ε ^ 3 ≤ 1 / 8 := by
          calc ε ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hε.le hε2 3
            _ = 1 / 8 := by norm_num
        calc ε ^ 5 = ε ^ 2 * ε ^ 3 := by ring
          _ ≤ ε ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = ε ^ 2 / 8 := by ring
      have hX : 11 / 4 * ε ^ 2 ≤ score H f - 2 * E := by linarith
      have hm_pos : (0 : ℝ) < ((2 * c : ℕ) : ℝ) := by rw [hmR]; positivity
      have hfinal : ε < score (thrFam k (2 * c) (2 ^ j₀ - c) H) f := by
        refine lt_of_lt_of_le ?_ hamp
        calc ε < (k : ℝ) / ((2 * c : ℕ) : ℝ) * (11 / 4 * ε ^ 2) := by
              rw [div_mul_eq_mul_div, lt_div_iff₀ hm_pos, hmR]
              nlinarith [mul_pos hk0 (pow_pos hε 2), mul_pos hε hcR]
          _ ≤ (k : ℝ) / ((2 * c : ℕ) : ℝ) * (score H f - 2 * E) :=
              mul_le_mul_of_nonneg_left hX (by positivity)
      -- fix the samples and the threshold
      have : Nonempty (Fin (2 * c)) := ⟨⟨0, by omega⟩⟩
      obtain ⟨⟨ys, θ⟩, hw⟩ := exists_corr_ge (thrFam k (2 * c) (2 ^ j₀ - c) H) f
      have hθ : 2 ^ j₀ - c + 1 + θ.val < 2 ^ (j₀ + 1 + 1) := by
        have hθlt := θ.isLt
        rw [pow_succ, pow_succ]
        omega
      obtain ⟨C', hC's, hC'e⟩ := exists_threshold (j₀ + 1)
        (List.ofFn fun i : Fin k => H (ys i)) (by rw [List.length_ofFn, hkdef]) s
        (fun F hF => by
          obtain ⟨i, rfl⟩ : ∃ i, H (ys i) = F := by simpa [List.mem_ofFn] using hF
          exact hcirc (ys i))
        (2 ^ j₀ - c + 1 + θ.val) hθ
      refine ⟨C', ?_, ?_⟩
      · have h1 : (C'.size : ℝ) ≤ (k : ℝ) * (s + 11) := by
          rw [hkR]; exact_mod_cast hC's
        have h2 : (k : ℝ) * (s + 11) ≤ k * (12 * s) :=
          mul_le_mul_of_nonneg_left (by linarith) hk0.le
        calc (C'.size : ℝ) ≤ k * (12 * s) := h1.trans h2
          _ ≤ 160 * I ^ 2 * L * (12 * s) := mul_le_mul_of_nonneg_right hk_hi (by positivity)
          _ = 1920 * I ^ 2 * L * s := by ring
      · have hev : C'.eval = thrFam k (2 * c) (2 ^ j₀ - c) H (ys, θ) := by
          funext x
          rw [hC'e]
          simp [thrFam, thr, cnt, List.sum_ofFn]
        rw [hev]
        exact hfinal.trans_le hw
