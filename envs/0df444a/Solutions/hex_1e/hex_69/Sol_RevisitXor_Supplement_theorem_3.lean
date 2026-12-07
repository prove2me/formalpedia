-- Prove2me | solution 1 for RevisitXor.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T07:06:21.19331+00:00
-- url     : https://prove2.me/submissions/316a00fb-5a84-4e7b-856c-fd05108ed7a8

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_af.hex_aa.Def_AffDisp4n_Circuit
import Definitions.hex_00.hex_b4.Def_AffDisp4n_Acyclic_eval

set_option autoImplicit false

open RevisitXor AffDisp4n

namespace RevisitXorThm3

/-! ### Signs, majority, correlation -/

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

/-- `Maj₃(z₁, z₂, z₃) = (z₁ + z₂ + z₃ - z₁ z₂ z₃) / 2` over `{-1, 1}`. -/
lemma sgn_maj (a b c : ZMod 2) :
    sgn (maj a b c) = (sgn a + sgn b + sgn c - sgn a * sgn b * sgn c) / 2 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;>
    simp [maj, sgn_zero, sgn_one, one_add_one] <;> norm_num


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

lemma sum_triple {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ p : ι × ι × ι, (a p.1 + a p.2.1 + a p.2.2 - a p.1 * a p.2.1 * a p.2.2) =
      3 * (Fintype.card ι : ℝ) ^ 2 * ∑ i, a i - (∑ i, a i) ^ 3 := by
  simp only [Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    Fintype.card_prod, Nat.cast_mul]
  ring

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

/-- The family of the majorities of three members of `H`. -/
def majFam {α Y : Type} (H : Y → α → ZMod 2) : Y × Y × Y → α → ZMod 2 :=
  fun y x => maj (H y.1 x) (H y.2.1 x) (H y.2.2 x)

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

/-- One level of majority maps the pointwise average `u` to `(3u - u³) / 2`. -/
lemma pavg_majFam {α Y : Type} [Fintype Y] [Nonempty Y] (H : Y → α → ZMod 2) (x : α) :
    pavg (majFam H) x = (3 * pavg H x - pavg H x ^ 3) / 2 := by
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∑ y : Y × Y × Y, sgn (majFam H y x) =
      (3 * (Fintype.card Y : ℝ) ^ 2 * ∑ y, sgn (H y x) - (∑ y, sgn (H y x)) ^ 3) / 2 := by
    rw [← sum_triple (fun y => sgn (H y x)), Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold majFam
    rw [sgn_maj]
  unfold pavg
  rw [h, Fintype.card_prod, Fintype.card_prod]
  push_cast
  field_simp

lemma abs_pavg_majFam_le {α Y : Type} [Fintype Y] [Nonempty Y] (H : Y → α → ZMod 2) (x : α) :
    |pavg (majFam H) x| ≤ 3 / 2 * |pavg H x| := by
  rw [pavg_majFam]
  have h1 := abs_le.mp (abs_pavg_le_one H x)
  generalize pavg H x = u at h1 ⊢
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hfac : (3 * u - u ^ 3) / 2 = (3 - u ^ 2) / 2 * u := by ring
  rw [hfac, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg u)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg u]

/-- One level of majority multiplies the score by `3/2`, up to a cubic error. -/
lemma score_majFam_ge {α Y : Type} [Fintype α] [Nonempty α] [Fintype Y] [Nonempty Y]
    (H : Y → α → ZMod 2) (f : α → ZMod 2) (a : ℝ) (ha : ∀ x, |pavg H x| ≤ a) :
    (3 * score H f - a ^ 3) / 2 ≤ score (majFam H) f := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hB : (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * pavg H x ^ 3 ≤ a ^ 3 := by
    rw [inv_mul_le_iff₀ hN]
    calc ∑ x, sgn (f x) * pavg H x ^ 3 ≤ ∑ _x : α, a ^ 3 := by
          refine Finset.sum_le_sum fun x _ => ?_
          calc sgn (f x) * pavg H x ^ 3 ≤ |sgn (f x) * pavg H x ^ 3| := le_abs_self _
            _ = |pavg H x| ^ 3 := by rw [abs_mul, abs_sgn, one_mul, abs_pow]
            _ ≤ a ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (ha x) 3
      _ = (Fintype.card α : ℝ) * a ^ 3 := by simp
  have hsum : ∑ x, sgn (f x) * ((3 * pavg H x - pavg H x ^ 3) / 2) =
      (3 * ∑ x, sgn (f x) * pavg H x - ∑ x, sgn (f x) * pavg H x ^ 3) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hsplit : score (majFam H) f = (3 * score H f -
      (Fintype.card α : ℝ)⁻¹ * ∑ x, sgn (f x) * pavg H x ^ 3) / 2 := by
    unfold score
    simp only [pavg_majFam]
    rw [hsum]
    ring
  rw [hsplit]
  linarith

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

/-- Three circuits and four more gates compute the majority of the three outputs. -/
lemma exists_maj (D₁ D₂ D₃ : Acyclic V) :
    ∃ C' : Acyclic V, C'.size = D₁.size + D₂.size + D₃.size + 4 ∧
      ∀ x, C'.eval x = maj (D₁.eval x) (D₂.eval x) (D₃.eval x) := by
  have h1 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₁ x D₁.out) :=
    avail_append_left _ (avail_append_left _ (avail_out D₁))
  have h2 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₂ x D₂.out) :=
    avail_append_left _ (avail_append_right _ (avail_out D₂))
  have h3 : Avail (append (append D₁ D₂) D₃) (fun x => srcVal D₃ x D₃.out) :=
    avail_append_right _ (avail_out D₃)
  obtain ⟨E₁, hs₁, hold₁, hA, -⟩ :=
    exists_gate h1 h2 (fun u v => (u + D₁.outNeg) + (v + D₂.outNeg))
  obtain ⟨E₂, hs₂, hold₂, hB, -⟩ :=
    exists_gate (hold₁ _ h1) (hold₁ _ h3) (fun u v => (u + D₁.outNeg) + (v + D₃.outNeg))
  obtain ⟨E₃, hs₃, hold₃, hC, -⟩ := exists_gate (hold₂ _ hA) hB (fun u v => u * v)
  obtain ⟨E₄, hs₄, -, -, hev⟩ :=
    exists_gate (hold₃ _ (hold₂ _ (hold₁ _ h1))) hC (fun u v => (u + D₁.outNeg) + v)
  refine ⟨E₄, ?_, fun x => ?_⟩
  · rw [hs₄, hs₃, hs₂, hs₁]
  · rw [hev]; rfl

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

/-! ### Circuits without gates -/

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

/-! ### The amplification -/

/-- A nonempty family of circuits of size at most `S` whose average sign at every point is at
most `a` in absolute value, and whose average correlation with `f` is at least `e`. -/
def Fam {n : ℕ} (f : Cube n → ZMod 2) (S : ℕ) (a e : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (H : Y → Cube n → ZMod 2),
    (∀ y, ∃ D : Circuit n, D.size ≤ S ∧ D.eval = H y) ∧ (∀ x, |pavg H x| ≤ a) ∧
      e ≤ score H f

/-- The family `y ↦ C(·, y) + f(y)` of hardwired circuits. -/
lemma fam_base {n : ℕ} (f : Cube n → ZMod 2) (C : Acyclic (Fin 2 × Fin n)) (a ε : ℝ)
    (ha : ∀ x : Cube n,
      |corr (fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2)) f| ≤ a)
    (hε : ε ≤ corr
      (fun xy : Cube n × Cube n =>
        C.eval (fun ji => if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2))
      (fun xy => f xy.1 + f xy.2)) :
    Fam f C.size a ε := by
  refine ⟨Cube n, inferInstance, inferInstance,
    fun y x => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2) + f y, ?_, ?_, ?_⟩
  · intro y
    exact ⟨subst C (hard1 y) (f y), le_refl _, funext fun x => hard1_eval C y (f y) x⟩
  · intro x
    exact ha x
  · exact hε.trans (le_of_eq (corr_two_copy
      (fun x y : Cube n => C.eval (fun ji => if ji.1 = 0 then x ji.2 else y ji.2)) f))

/-- One level of majority of three. -/
lemma fam_step {n : ℕ} {f : Cube n → ZMod 2} {S : ℕ} {a e : ℝ} (h : Fam f S a e) :
    Fam f (3 * S + 4) (3 / 2 * a) ((3 * e - a ^ 3) / 2) := by
  obtain ⟨Y, _, _, H, hC, ha, he⟩ := h
  refine ⟨Y × Y × Y, inferInstance, inferInstance, majFam H, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨D₁, hs₁, he₁⟩ := hC y.1
    obtain ⟨D₂, hs₂, he₂⟩ := hC y.2.1
    obtain ⟨D₃, hs₃, he₃⟩ := hC y.2.2
    obtain ⟨C', hs, hev⟩ := exists_maj D₁ D₂ D₃
    refine ⟨C', by omega, ?_⟩
    funext x
    rw [hev, he₁, he₂, he₃]
    rfl
  · intro x
    exact (abs_pavg_majFam_le H x).trans (mul_le_mul_of_nonneg_left (ha x) (by norm_num))
  · have := score_majFam_ge H f a ha
    linarith

/-- `d` levels of majority of three. -/
lemma fam_iter {n : ℕ} {f : Cube n → ZMod 2} {s : ℕ} {a ε : ℝ} (h : Fam f s a ε) (d : ℕ) :
    ∃ S : ℕ, S + 2 ≤ 3 ^ d * (s + 2) ∧
      Fam f S ((3 / 2) ^ d * a)
        ((3 / 2) ^ d * (ε - 4 / 15 * (((3 / 2 : ℝ) ^ d) ^ 2 - 1) * a ^ 3)) := by
  induction d with
  | zero => exact ⟨s, by simp, by simpa using h⟩
  | succ d ih =>
    obtain ⟨S, hS, hF⟩ := ih
    refine ⟨3 * S + 4, ?_, ?_⟩
    · calc 3 * S + 4 + 2 = 3 * (S + 2) := by ring
        _ ≤ 3 * (3 ^ d * (s + 2)) := Nat.mul_le_mul_left 3 hS
        _ = 3 ^ (d + 1) * (s + 2) := by ring
    · have := fam_step hF
      convert this using 1
      · rw [pow_succ]; ring
      · rw [pow_succ]; ring

lemma fam_extract {n : ℕ} {f : Cube n → ZMod 2} {S : ℕ} {a e : ℝ} (h : Fam f S a e) :
    ∃ D : Circuit n, D.size ≤ S ∧ e ≤ corr D.eval f := by
  obtain ⟨Y, _, _, H, hC, -, he⟩ := h
  obtain ⟨y, hy⟩ := exists_corr_ge H f
  obtain ⟨D, hs, hev⟩ := hC y
  refine ⟨D, hs, ?_⟩
  rw [hev]
  exact he.trans hy

/-! ### The choice of the depth -/

/-- With `x = ε^{1/12}` and `9^d ≤ 1/ε < 9^{d+1}`: `3^d ≤ √(1/ε)`, and `d` levels of majority
started from the threshold `x^{11} = ε^{11/12}` reach correlation at least `x^{11}`. -/
lemma numeric (ε : ℝ) (hε : 0 < ε) (hεr : ε ≤ 1 / 331776) :
    ∃ (d : ℕ) (x : ℝ), 0 < x ∧ x ≤ 1 ∧ x ^ 12 = ε ∧ Real.rpow ε (1 - 1 / 12) = x ^ 11 ∧
      (3 : ℝ) ^ d ≤ Real.sqrt (1 / ε) ∧
      x ^ 11 ≤ (3 / 2) ^ d * (ε - 4 / 15 * (((3 / 2 : ℝ) ^ d) ^ 2 - 1) * (x ^ 11) ^ 3) := by
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ε ^ ((1 : ℝ) / 12) := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ Real.rpow_pos_of_pos hε _
  have hx1 : x ≤ 1 := hx ▸ Real.rpow_le_one hε.le hε1 (by norm_num)
  have hx12 : x ^ 12 = ε := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hT : Real.rpow ε (1 - 1 / 12) = x ^ 11 := by
    rw [Real.rpow_eq_pow, hx, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have h1ε : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  obtain ⟨d, hd1, hd2⟩ := exists_nat_pow_near h1ε (by norm_num : (1 : ℝ) < 9)
  have hd1' : (9 : ℝ) ^ d * ε ≤ 1 := by rwa [le_div_iff₀ hε] at hd1
  have hd2' : 1 < (9 : ℝ) ^ d * 9 * ε := by
    rw [div_lt_iff₀ hε, pow_succ] at hd2; exact hd2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (3 / 2) ^ d := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := hp ▸ one_le_pow₀ (by norm_num)
  have hp2 : p ^ 2 ≤ 9 ^ d := by
    rw [hp, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hp12 : ((9 : ℝ) ^ d) ^ 2 ≤ p ^ 12 := by
    rw [hp, ← pow_mul, ← pow_mul, mul_comm d 2, mul_comm d 12, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hpx : 2 ≤ p * x := by
    have h : (2 : ℝ) ^ 12 ≤ (p * x) ^ 12 := by
      rw [mul_pow, hx12]
      have h1 : 1 < ((9 : ℝ) ^ d * 9 * ε) ^ 2 := one_lt_pow₀ hd2' (by norm_num)
      have h3 : 4096 * (81 * ε) < ((9 : ℝ) ^ d) ^ 2 * ε * (81 * ε) := by nlinarith
      have h4 : (4096 : ℝ) < ((9 : ℝ) ^ d) ^ 2 * ε :=
        lt_of_mul_lt_mul_right h3 (by positivity)
      have h5 : ((9 : ℝ) ^ d) ^ 2 * ε ≤ p ^ 12 * ε := mul_le_mul_of_nonneg_right hp12 hε.le
      norm_num
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  refine ⟨d, x, hx0, hx1, hx12, hT, ?_, ?_⟩
  · rw [Real.le_sqrt' (by positivity)]
    calc ((3 : ℝ) ^ d) ^ 2 = 9 ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ 1 / ε := hd1
  · rw [← hp]
    have hx9 : x ^ 9 ≤ 1 := pow_le_one₀ hx0.le hx1
    have hα3 : (x ^ 11) ^ 3 ≤ ε ^ 2 := by
      rw [← hx12]
      calc (x ^ 11) ^ 3 = (x ^ 12) ^ 2 * x ^ 9 := by ring
        _ ≤ (x ^ 12) ^ 2 * 1 := mul_le_mul_of_nonneg_left hx9 (by positivity)
        _ = (x ^ 12) ^ 2 := mul_one _
    have hp20 : 0 ≤ p ^ 2 - 1 := by nlinarith
    have herr : (p ^ 2 - 1) * (x ^ 11) ^ 3 ≤ ε := by
      calc (p ^ 2 - 1) * (x ^ 11) ^ 3 ≤ (p ^ 2 - 1) * ε ^ 2 :=
            mul_le_mul_of_nonneg_left hα3 hp20
        _ ≤ p ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 9 ^ d * ε ^ 2 := mul_le_mul_of_nonneg_right hp2 (by positivity)
        _ = (9 ^ d * ε) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hd1' hε.le
        _ = ε := one_mul ε
    have h1 : ε / 2 ≤ ε - 4 / 15 * (p ^ 2 - 1) * (x ^ 11) ^ 3 := by nlinarith
    have hx11 : 0 ≤ x ^ 11 := by positivity
    calc x ^ 11 = 2 * x ^ 11 / 2 := by ring
      _ ≤ (p * x) * x ^ 11 / 2 := by nlinarith
      _ = p * (ε / 2) := by rw [← hx12]; ring
      _ ≤ p * (ε - 4 / 15 * (p ^ 2 - 1) * (x ^ 11) ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

end RevisitXorThm3

open RevisitXorThm3 in
theorem solution :
    ∃ cSize cPower cRange : ℝ, 0 < cSize ∧ 0 < cPower ∧ 0 < cRange ∧
      ∀ (n s : ℕ) (f : Cube n → ZMod 2) (C : AffDisp4n.Acyclic (Fin 2 × Fin n))
        (ε : ℝ), C.size = s → 0 < ε → ε ≤ cRange →
        ε ≤ corr
          (fun xy : Cube n × Cube n ↦
            C.eval (fun ji ↦ if ji.1 = 0 then xy.1 ji.2 else xy.2 ji.2))
          (fun xy ↦ f xy.1 + f xy.2) →
        ∃ C' : AffDisp4n.Circuit n,
          (C'.size : ℝ) ≤ cSize * Real.sqrt (1 / ε) * (s : ℝ) ∧
          Real.rpow ε (1 - cPower) ≤ corr C'.eval f := by
  refine ⟨3, 1 / 12, 1 / 331776, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n s f C ε hsize hε hεr hcorr
  subst hsize
  obtain ⟨d, x, hx0, hx1, hx12, hT, hd3, hmain⟩ := numeric ε hε hεr
  rw [hT]
  have hsq : (1 : ℝ) ≤ Real.sqrt (1 / ε) := (one_le_pow₀ (by norm_num)).trans hd3
  by_cases hs : C.size = 0
  · -- no gates: a constant or a literal already works
    have hTε : x ^ 11 * x ^ 11 ≤ ε := by
      calc x ^ 11 * x ^ 11 = x ^ 12 * x ^ 10 := by ring
        _ ≤ x ^ 12 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1) (by positivity)
        _ = ε := by rw [mul_one, hx12]
    obtain ⟨C', hC's, hC'⟩ := size_zero_case f C hs ε (x ^ 11) hTε hcorr
    refine ⟨C', ?_, hC'⟩
    rw [hC's, hs]
    simp
  · by_cases hex : ∃ x₀ : Cube n, x ^ 11 ≤
        |corr (fun y : Cube n => C.eval (fun ji => if ji.1 = 0 then x₀ ji.2 else y ji.2)) f|
    · -- some `C(x₀, ·)` or its complement already has correlation `≥ ε^{11/12}`
      obtain ⟨x₀, hx₀⟩ := hex
      obtain ⟨C', hC's, hC'⟩ := exists_hard0_abs C f x₀
      refine ⟨C', ?_, hx₀.trans hC'⟩
      rw [hC's]
      calc (C.size : ℝ) = 1 * C.size := (one_mul _).symm
        _ ≤ 3 * Real.sqrt (1 / ε) * C.size :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · -- otherwise `d` levels of majority of three amplify the correlation
      push Not at hex
      have hF := fam_base f C (x ^ 11) ε (fun x₀ => (hex x₀).le) hcorr
      obtain ⟨S, hS, hF'⟩ := fam_iter hF d
      obtain ⟨D, hDs, hD⟩ := fam_extract hF'
      refine ⟨D, ?_, hmain.trans hD⟩
      have h1 : D.size ≤ 3 ^ d * (3 * C.size) := by
        have h2 : 3 ^ d * (C.size + 2) ≤ 3 ^ d * (3 * C.size) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : (D.size : ℝ) ≤ (3 : ℝ) ^ d * (3 * C.size) := by exact_mod_cast h1
      calc (D.size : ℝ) ≤ (3 : ℝ) ^ d * (3 * C.size) := h2
        _ ≤ Real.sqrt (1 / ε) * (3 * C.size) :=
            mul_le_mul_of_nonneg_right hd3 (by positivity)
        _ = 3 * Real.sqrt (1 / ε) * C.size := by ring
