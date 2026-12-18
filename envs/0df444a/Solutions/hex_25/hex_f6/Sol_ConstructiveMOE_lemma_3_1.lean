-- Prove2me | solution 1 for ConstructiveMOE.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:39:48.58329+00:00
-- url     : https://prove2.me/submissions/9c32e225-57f0-4548-b03f-5bb2b7fa0404

import Mathlib
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_eb.hex_d6.Def_ConstructiveMOE_Channel
import Definitions.hex_89.hex_79.Def_ConstructiveMOE_FreeHaar
import Definitions.hex_6b.hex_f6.Def_ConstructiveMOE_TA

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Matrix
open scoped ComplexOrder ENNReal

open ConstructiveMOE

namespace FH

variable {Γ : Type*} [Group Γ]

lemma leftReg_apply (g : Γ) (f : L2 Γ) (h : Γ) : (leftReg g f) h = f (g⁻¹ * h) := rfl

lemma leftReg_mul (g g' : Γ) : leftReg (g * g') = leftReg g * leftReg g' := by
  ext f h
  simp only [ContinuousLinearMap.mul_apply, leftReg_apply, _root_.mul_inv_rev, mul_assoc]

lemma leftReg_one : leftReg (1 : Γ) = 1 := by
  ext f h
  simp [leftReg_apply]

lemma inner_leftReg (g : Γ) (f f' : L2 Γ) :
    inner ℂ (leftReg g f) f' = inner ℂ f (leftReg g⁻¹ f') := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [leftReg_apply, inv_inv]
  rw [← (Equiv.mulLeft g).tsum_eq]
  simp [Equiv.coe_mulLeft]

lemma star_leftReg (g : Γ) : star (leftReg g) = leftReg g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f f'
  rw [inner_leftReg, inv_inv]

lemma basisVec_self (h : Γ) : (basisVec h : Γ → ℂ) h = 1 := by
  classical
  unfold basisVec
  exact lp.single_apply_self (E := fun _ : Γ => ℂ) 2 h (1 : ℂ)

lemma basisVec_ne (h x : Γ) (hx : x ≠ h) : (basisVec h : Γ → ℂ) x = 0 := by
  classical
  unfold basisVec
  exact lp.single_apply_ne (E := fun _ : Γ => ℂ) 2 h (1 : ℂ) hx

lemma leftReg_basisVec (g h : Γ) : leftReg g (basisVec h) = basisVec (g * h) := by
  ext x
  rw [leftReg_apply]
  by_cases hx : x = g * h
  · subst hx; simp [basisVec_self]
  · rw [basisVec_ne _ _ hx, basisVec_ne]
    intro e; apply hx; rw [← e]; simp

lemma tauFree_leftReg [DecidableEq Γ] (w : Γ) : tauFree (leftReg w) = if w = 1 then 1 else 0 := by
  unfold tauFree
  rw [leftReg_basisVec, mul_one, lp.inner_eq_tsum]
  rw [tsum_eq_single (1 : Γ)]
  · by_cases hw : w = 1
    · subst hw; simp [basisVec_self]
    · rw [if_neg hw, basisVec_self, basisVec_ne _ _ (Ne.symm hw)]; simp
  · intro x hx
    rw [basisVec_ne _ _ hx]; simp

end FH

namespace FH

/-- noncommutative multinomial expansion -/
lemma sum_pow_expand {X R : Type*} [Fintype X] [Ring R] (f : X → R) :
    ∀ m : ℕ, (∑ x, f x) ^ m = ∑ s : Fin m → X, (List.ofFn fun ℓ => f (s ℓ)).prod := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    simp [Fin.consEquiv, List.ofFn_succ]

lemma listprod_smul {R : Type*} [Ring R] [Algebra ℂ R] :
    ∀ (m : ℕ) (c : Fin m → ℂ) (X : Fin m → R),
    (List.ofFn fun ℓ => c ℓ • X ℓ).prod = (∏ ℓ, c ℓ) • (List.ofFn X).prod := by
  intro m
  induction m with
  | zero => intro c X; simp
  | succ m ih =>
    intro c X
    rw [List.ofFn_succ, List.prod_cons, ih (fun ℓ => c ℓ.succ) (fun ℓ => X ℓ.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_smul_comm, mul_smul]

variable {Γ : Type*} [Group Γ]

lemma leftReg_listprod : ∀ (m : ℕ) (x : Fin m → Γ),
    (List.ofFn fun ℓ => leftReg (x ℓ)).prod = leftReg (List.ofFn x).prod := by
  intro m
  induction m with
  | zero => intro x; simp [leftReg_one]
  | succ m ih =>
    intro x
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, leftReg_mul]

lemma lamG_mul [DecidableEq Γ] [Fintype Γ] (g h : Γ) : lamG g * lamG h = lamG (g * h) := by
  ext x y
  simp only [lamG, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (h * y)]
  · simp [mul_assoc]
  · intro b _ hb; simp [hb]
  · simp

lemma lamG_one [DecidableEq Γ] : lamG (1 : Γ) = 1 := by
  ext x y; simp [lamG, Matrix.one_apply]

lemma lamG_conjT [DecidableEq Γ] (g : Γ) : (lamG g)ᴴ = lamG g⁻¹ := by
  ext x y
  simp only [lamG, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y = g * x
  · rw [if_pos h, if_pos (by rw [h]; simp)]; simp
  · rw [if_neg h, if_neg (by intro e; apply h; rw [e]; simp)]; simp

lemma lamG_listprod [DecidableEq Γ] [Fintype Γ] : ∀ (m : ℕ) (x : Fin m → Γ),
    (List.ofFn fun ℓ => lamG (x ℓ)).prod = lamG (List.ofFn x).prod := by
  intro m
  induction m with
  | zero => intro x; simp [lamG_one]
  | succ m ih =>
    intro x
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, lamG_mul]

lemma trace_lamG [DecidableEq Γ] [Fintype Γ] (g : Γ) :
    (lamG g).trace = if g = 1 then (Fintype.card Γ : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, lamG, Matrix.of_apply]
  by_cases hg : g = 1
  · subst hg; simp
  · rw [if_neg hg]
    apply Finset.sum_eq_zero; intro x _
    rw [if_neg]; intro e
    apply hg
    have := congrArg (· * x⁻¹) e
    simpa using this.symm

end FH

namespace FH

section exp

variable {k : ℕ}

/-- off-diagonal coefficients -/
def Aoff (A : Matrix (Fin k) (Fin k) ℂ) (p : Fin k × Fin k) : ℂ := if p.1 = p.2 then 0 else A p.1 p.2

def wf {n : ℕ} (s : Fin n → Fin k × Fin k) : FreeGroup (Fin k) :=
  (List.ofFn fun ℓ => (FreeGroup.of (s ℓ).1)⁻¹ * FreeGroup.of (s ℓ).2).prod

lemma TAfree_eq (A : Matrix (Fin k) (Fin k) ℂ) :
    TAfree A = ∑ p : Fin k × Fin k, Aoff A p • leftReg ((FreeGroup.of p.1)⁻¹ * FreeGroup.of p.2) := by
  unfold TAfree
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp only [Aoff]
  split_ifs
  · simp
  · rw [star_leftReg, ← leftReg_mul]

lemma tauFree_sum {Γ : Type*} [Group Γ] {ι : Type*} (s : Finset ι) (c : ι → ℂ) (X : ι → L2 Γ →L[ℂ] L2 Γ) :
    tauFree (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * tauFree (X i) := by
  unfold tauFree
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [ContinuousLinearMap.smul_apply, inner_smul_right]

lemma tauFree_pow (A : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) :
    tauFree (TAfree A ^ n) = ∑ s : Fin n → Fin k × Fin k, (∏ ℓ, Aoff A (s ℓ)) * (if wf s = 1 then 1 else 0) := by
  rw [TAfree_eq, sum_pow_expand]
  simp_rw [listprod_smul, leftReg_listprod]
  rw [tauFree_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [tauFree_leftReg]
  rfl

end exp

section expG

variable {k m : ℕ} [NeZero k]

def wG {n : ℕ} (s : Fin n → Fin k × Fin k) : SLmod k m :=
  (List.ofFn fun ℓ => (aMod k m (s ℓ).1)⁻¹ * aMod k m (s ℓ).2).prod

lemma TA_eq (A : Matrix (Fin k) (Fin k) ℂ) :
    TA k m A = ∑ p : Fin k × Fin k, Aoff A p • lamG ((aMod k m p.1)⁻¹ * aMod k m p.2) := by
  unfold TA
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp only [Aoff]
  split_ifs
  · simp
  · rw [Ugen, Ugen, lamG_conjT, lamG_mul]

lemma ntr_pow (A : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) :
    ntr (TA k m A ^ n) = ∑ s : Fin n → Fin k × Fin k, (∏ ℓ, Aoff A (s ℓ)) *
      (if wG (m := m) s = 1 then 1 else 0) := by
  rw [TA_eq, sum_pow_expand]
  simp_rw [listprod_smul, lamG_listprod]
  unfold ntr
  rw [Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro s _
  rw [Matrix.trace_smul, trace_lamG, smul_eq_mul]
  have hc : (Fintype.card (SLmod k m) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (SLmod k m) := Fintype.card_pos
    exact_mod_cast this.ne'
  by_cases h : (List.ofFn fun ℓ => (aMod k m (s ℓ).1)⁻¹ * aMod k m (s ℓ).2).prod = 1
  · have h' : wG (m := m) s = 1 := h
    rw [if_pos h, if_pos h']; field_simp
  · have h' : ¬ wG (m := m) s = 1 := h
    rw [if_neg h, if_neg h']; simp

lemma wG_eq {n : ℕ} (s : Fin n → Fin k × Fin k) :
    wG (m := m) s = FreeGroup.lift (aMod k m) (wf s) := by
  unfold wG wf
  rw [map_list_prod, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext ℓ
  simp [Function.comp]

end expG

end FH

namespace L5

def Bm (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2 * d; 0, 1]
def Am (e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2 * e, 1]

lemma Bm_mul (a b : ℤ) : Bm a * Bm b = Bm (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Am_mul (a b : ℤ) : Am a * Am b = Am (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Bm_zero : Bm 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]

lemma Am_zero : Am 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am]

def Tm (w e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Bm w * Am e * Bm (-w)

end L5

namespace L6

open L5

/-- letters: `(i, true)` is `T_i`, `(i, false)` is `T_i⁻¹` -/
abbrev Ltr (M : ℕ) := Fin M × Bool

def sg (b : Bool) : ℤ := if b then 1 else -1

def Tl {M : ℕ} (x : Ltr M) : Matrix (Fin 2) (Fin 2) ℤ := Tm ((x.1 : ℕ) : ℤ) (sg x.2)

def Gl {M : ℕ} (h : List (Ltr M)) : Matrix (Fin 2) (Fin 2) ℤ := (h.map Tl).prod

/-- adjacent letters cancel -/
def Canc {M : ℕ} (x y : Ltr M) : Prop := x.1 = y.1 ∧ x.2 ≠ y.2

instance {M : ℕ} (x y : Ltr M) : Decidable (Canc x y) := by unfold Canc; infer_instance

def Red {M : ℕ} : List (Ltr M) → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => ¬ Canc x y ∧ Red (y :: t)

def push {M : ℕ} (x : Ltr M) : List (Ltr M) → List (Ltr M)
  | [] => [x]
  | y :: t => if Canc x y then t else x :: y :: t

lemma Tm_add (w a b : ℤ) : Tm w a * Tm w b = Tm w (a + b) := by
  simp only [Tm]
  rw [show Bm w * Am a * Bm (-w) * (Bm w * Am b * Bm (-w)) =
    Bm w * Am a * (Bm (-w) * Bm w) * Am b * Bm (-w) by simp only [Matrix.mul_assoc]]
  rw [Bm_mul, neg_add_cancel, Bm_zero, Matrix.mul_one, Matrix.mul_assoc (Bm w), Am_mul]

lemma Tm_zero (w : ℤ) : Tm w 0 = 1 := by
  simp only [Tm, Am_zero, Matrix.mul_one, Bm_mul, add_neg_cancel, Bm_zero]

lemma Tl_canc {M : ℕ} (x y : Ltr M) (h : Canc x y) : Tl x * Tl y = 1 := by
  obtain ⟨h1, h2⟩ := h
  simp only [Tl, h1, Tm_add]
  have : sg x.2 + sg y.2 = 0 := by
    cases hx : x.2 <;> cases hy : y.2 <;> simp_all [sg]
  rw [this, Tm_zero]

lemma Gl_push {M : ℕ} (x : Ltr M) (h : List (Ltr M)) : Gl (push x h) = Tl x * Gl h := by
  cases h with
  | nil => simp [push, Gl]
  | cons y t =>
    simp only [push]
    split_ifs with hc
    · simp only [Gl, List.map_cons, List.prod_cons, ← Matrix.mul_assoc, Tl_canc x y hc,
        Matrix.one_mul]
    · simp [Gl]

lemma Red_tail {M : ℕ} (x : Ltr M) (t : List (Ltr M)) (h : Red (x :: t)) : Red t := by
  cases t with
  | nil => trivial
  | cons y t => exact h.2

lemma push_red {M : ℕ} (x : Ltr M) (h : List (Ltr M)) (hr : Red h) : Red (push x h) := by
  cases h with
  | nil => simp [push, Red]
  | cons y t =>
    simp only [push]
    split_ifs with hc
    · exact Red_tail y t hr
    · exact ⟨hc, hr⟩

lemma push_len {M : ℕ} (x : Ltr M) (h : List (Ltr M)) : (push x h).length ≤ h.length + 1 := by
  cases h with
  | nil => simp [push]
  | cons y t =>
    simp only [push]
    split_ifs <;> simp <;> omega

/-- free reduction of a list -/
def redl {M : ℕ} (l : List (Ltr M)) : List (Ltr M) := l.foldr push []

lemma redl_cons {M : ℕ} (x : Ltr M) (l : List (Ltr M)) : redl (x :: l) = push x (redl l) := rfl

lemma Gl_redl {M : ℕ} : ∀ l : List (Ltr M), Gl (redl l) = Gl l
  | [] => rfl
  | x :: l => by rw [redl_cons, Gl_push, Gl_redl l]; simp [Gl]

lemma redl_red {M : ℕ} : ∀ l : List (Ltr M), Red (redl l)
  | [] => by simp [redl, Red]
  | x :: l => by rw [redl_cons]; exact push_red x _ (redl_red l)

lemma redl_len {M : ℕ} : ∀ l : List (Ltr M), (redl l).length ≤ l.length
  | [] => by simp [redl]
  | x :: l => by
    rw [redl_cons]
    have := push_len x (redl l)
    have := redl_len l
    simp only [List.length_cons]; omega

/-! ping-pong -/

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

/-- entries of `Tm w e` -/
lemma Tm_eq (w e : ℤ) : Tm w e = !![1 + 4 * w * e, -(8 * w ^ 2 * e); 2 * e, 1 - 4 * w * e] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Tm, Bm, Am, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- the column `G (1,0)ᵀ` -/
def col {M : ℕ} (h : List (Ltr M)) : ℤ × ℤ := (Gl h 0 0, Gl h 1 0)

lemma col_cons {M : ℕ} (x : Ltr M) (t : List (Ltr M)) :
    col (x :: t) = ((1 + 4 * (x.1 : ℤ) * sg x.2) * (col t).1 - 8 * (x.1 : ℤ) ^ 2 * sg x.2 * (col t).2,
      2 * sg x.2 * (col t).1 + (1 - 4 * (x.1 : ℤ) * sg x.2) * (col t).2) := by
  simp only [col, Gl, List.map_cons, List.prod_cons]
  simp only [Tl, Tm_eq, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  constructor <;> ring

lemma col_nil {M : ℕ} : col ([] : List (Ltr M)) = (1, 0) := by simp [col, Gl]

lemma step_same (z1 z2 e P : ℤ) (he : e = 1 ∨ e = -1) (i1 : |z1| < |z2|) (i2 : 0 < e * z1 * z2)
    (i3 : |z2| ≤ P) :
    |z1| < |z2 + 2 * e * z1| ∧ 0 < e * z1 * (z2 + 2 * e * z1) ∧ |z2 + 2 * e * z1| ≤ 3 * P := by
  have hz1ne : z1 ≠ 0 := by rintro h; rw [h] at i2; simp at i2
  rw [abs_le] at i3
  rcases he with h | h <;> subst h <;> rcases lt_or_gt_of_ne hz1ne with hneg | hpos
  · have hz2 : z2 < 0 := by nlinarith
    rw [abs_of_neg hneg] at i1 ⊢; rw [abs_of_neg hz2] at i1
    rw [abs_of_neg (by linarith : z2 + 2 * 1 * z1 < 0)]
    exact ⟨by linarith, by nlinarith, by linarith⟩
  · have hz2 : 0 < z2 := by nlinarith
    rw [abs_of_pos hpos] at i1 ⊢; rw [abs_of_pos hz2] at i1
    rw [abs_of_pos (by linarith : 0 < z2 + 2 * 1 * z1)]
    exact ⟨by linarith, by nlinarith, by linarith⟩
  · have hz2 : 0 < z2 := by nlinarith
    rw [abs_of_neg hneg] at i1 ⊢; rw [abs_of_pos hz2] at i1
    rw [abs_of_pos (by linarith : 0 < z2 + 2 * (-1) * z1)]
    exact ⟨by linarith, by nlinarith, by linarith⟩
  · have hz2 : z2 < 0 := by nlinarith
    rw [abs_of_pos hpos] at i1 ⊢; rw [abs_of_neg hz2] at i1
    rw [abs_of_neg (by linarith : z2 + 2 * (-1) * z1 < 0)]
    exact ⟨by linarith, by nlinarith, by linarith⟩

lemma step_diff (z1 z2 d e P m : ℤ) (he : e = 1 ∨ e = -1) (hd1 : 1 ≤ |d|) (hdM : |d| ≤ m - 1)
    (i1 : |z1| < |z2|) (i3 : |z2| ≤ P) :
    |z1 + 2 * d * z2| < |z2 + 2 * e * (z1 + 2 * d * z2)| ∧
    0 < e * (z1 + 2 * d * z2) * (z2 + 2 * e * (z1 + 2 * d * z2)) ∧
    |z2 + 2 * e * (z1 + 2 * d * z2)| ≤ (4 * m - 1) * P := by
  set u1 := z1 + 2 * d * z2 with hu1
  have h2 : |2 * d * z2| = 2 * |d| * |z2| := by rw [abs_mul, abs_mul]; norm_num
  have hu1big : |z2| < |u1| := by
    have h3 : |2 * d * z2| - |z1| ≤ |u1| := by
      have := abs_sub_abs_le_abs_sub (2 * d * z2) (-z1)
      rw [abs_neg] at this
      calc |2 * d * z2| - |z1| ≤ |2 * d * z2 - -z1| := this
        _ = |u1| := by rw [hu1]; ring_nf
    rw [h2] at h3
    nlinarith [abs_nonneg z2, abs_nonneg z1]
  have hu1le : |u1| ≤ (2 * m - 1) * |z2| := by
    calc |u1| ≤ |z1| + |2 * d * z2| := by rw [hu1]; exact abs_add_le _ _
      _ = |z1| + 2 * |d| * |z2| := by rw [h2]
      _ ≤ (2 * m - 1) * |z2| := by nlinarith [abs_nonneg z2]
  have hez : |e * z2| = |z2| := by rcases he with h | h <;> rw [h] <;> simp
  have heu : |2 * e * u1| = 2 * |u1| := by
    rw [abs_mul, abs_mul]; rcases he with h | h <;> rw [h] <;> simp
  have hlow : 2 * |u1| - |z2| ≤ |z2 + 2 * e * u1| := by
    have := abs_sub_abs_le_abs_sub (2 * e * u1) (-z2)
    rw [abs_neg, heu] at this
    calc 2 * |u1| - |z2| ≤ |2 * e * u1 - -z2| := this
      _ = |z2 + 2 * e * u1| := by ring_nf
  have hup : |z2 + 2 * e * u1| ≤ |z2| + 2 * |u1| := by
    calc |z2 + 2 * e * u1| ≤ |z2| + |2 * e * u1| := abs_add_le _ _
      _ = |z2| + 2 * |u1| := by rw [heu]
  have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  refine ⟨by linarith, ?_, ?_⟩
  · have : e * u1 * (z2 + 2 * e * u1) = e * u1 * z2 + 2 * (e * e) * (u1 * u1) := by ring
    rw [this, hee]
    have h4 : |e * u1 * z2| = |u1| * |z2| := by
      rw [abs_mul, abs_mul]; rcases he with h | h <;> rw [h] <;> simp
    have h5 : -(|u1| * |z2|) ≤ e * u1 * z2 := by
      have := neg_abs_le (e * u1 * z2); rw [h4] at this; exact this
    have h6 : u1 * u1 = |u1| * |u1| := by rw [abs_mul_abs_self u1]
    nlinarith [abs_nonneg u1, abs_nonneg z2]
  · have hm : (1 : ℤ) ≤ m := by linarith [abs_nonneg d]
    calc |z2 + 2 * e * u1| ≤ |z2| + 2 * |u1| := hup
      _ ≤ |z2| + 2 * ((2 * m - 1) * |z2|) := by linarith
      _ = (4 * m - 1) * |z2| := by ring
      _ ≤ (4 * m - 1) * P := mul_le_mul_of_nonneg_left i3 (by linarith)

/-- invariant: with `w` the head index and `ε` its sign, `z = (c₁ - 2 w c₂, c₂)` satisfies
`|z₁| < |z₂|`, `ε z₁ z₂ > 0` and `|z₂| ≤ 2 (4M-1)^(len-1)` -/
lemma pingpong {M : ℕ} (hM : 1 ≤ M) : ∀ (x : Ltr M) (t : List (Ltr M)), Red (x :: t) →
    |(col (x :: t)).1 - 2 * ((x.1 : ℕ) : ℤ) * (col (x :: t)).2| < |(col (x :: t)).2| ∧
    0 < sg x.2 * ((col (x :: t)).1 - 2 * ((x.1 : ℕ) : ℤ) * (col (x :: t)).2) * (col (x :: t)).2 ∧
    |(col (x :: t)).2| ≤ 2 * (4 * (M : ℤ) - 1) ^ t.length := by
  intro x t
  induction t generalizing x with
  | nil =>
    intro _
    have hc : col [x] = (1 + 4 * ((x.1 : ℕ) : ℤ) * sg x.2, 2 * sg x.2) := by
      rw [col_cons, col_nil]; simp
    rw [hc]
    simp only [List.length_nil, pow_zero]
    have e1 : 1 + 4 * ((x.1 : ℕ) : ℤ) * sg x.2 - 2 * ((x.1 : ℕ) : ℤ) * (2 * sg x.2) = 1 := by ring
    rw [e1]
    rcases sg_cases x.2 with h | h <;> rw [h] <;> norm_num
  | cons y t ih =>
    intro hr
    have hyt : Red (y :: t) := Red_tail x _ hr
    have hxy : ¬ Canc x y := hr.1
    obtain ⟨i1, i2, i3⟩ := ih y hyt
    have key : ∀ (c1 c2 wx wy ex : ℤ),
        (1 + 4 * wx * ex) * c1 - 8 * wx ^ 2 * ex * c2 - 2 * wx * (2 * ex * c1 + (1 - 4 * wx * ex) * c2)
          = (c1 - 2 * wy * c2) + 2 * (wy - wx) * c2 ∧
        2 * ex * c1 + (1 - 4 * wx * ex) * c2 =
          c2 + 2 * ex * ((c1 - 2 * wy * c2) + 2 * (wy - wx) * c2) := by
      intro c1 c2 wx wy ex; constructor <;> ring
    rw [col_cons x (y :: t)]
    simp only
    obtain ⟨k1, k2⟩ := key (col (y :: t)).1 (col (y :: t)).2 ((x.1 : ℕ) : ℤ) ((y.1 : ℕ) : ℤ) (sg x.2)
    rw [k1, k2]
    have hlen : ((y :: t).length) = t.length + 1 := rfl
    rw [hlen, pow_succ]
    have hM1 : (3 : ℤ) ≤ 4 * (M : ℤ) - 1 := by
      have : (1 : ℤ) ≤ M := by exact_mod_cast hM
      linarith
    have hP : 0 ≤ 2 * (4 * (M : ℤ) - 1) ^ t.length := by positivity
    by_cases hw : x.1 = y.1
    · have hd0 : ((y.1 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ) = 0 := by rw [hw]; ring
      have hs : x.2 = y.2 := by
        by_contra hne; exact hxy ⟨hw, hne⟩
      rw [hd0]
      simp only [mul_zero, zero_mul, add_zero]
      have i2' : 0 < sg x.2 * ((col (y :: t)).1 - 2 * ((y.1 : ℕ) : ℤ) * (col (y :: t)).2) *
          (col (y :: t)).2 := by rw [hs]; exact i2
      obtain ⟨j1, j2, j3⟩ := step_same _ _ (sg x.2) _ (sg_cases _) i1 i2' i3
      refine ⟨j1, j2, ?_⟩
      calc _ ≤ 3 * (2 * (4 * (M : ℤ) - 1) ^ t.length) := j3
        _ ≤ 2 * ((4 * (M : ℤ) - 1) ^ t.length * (4 * (M : ℤ) - 1)) := by nlinarith
    · have hdne : ((y.1 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ) ≠ 0 := by
        intro h0; apply hw; apply Fin.ext
        have : ((y.1 : ℕ) : ℤ) = ((x.1 : ℕ) : ℤ) := by linarith
        exact_mod_cast this.symm
      have hdabs : 1 ≤ |((y.1 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ)| := Int.one_le_abs hdne
      have hxM : ((x.1 : ℕ) : ℤ) < M := by exact_mod_cast x.1.2
      have hyM : ((y.1 : ℕ) : ℤ) < M := by exact_mod_cast y.1.2
      have hdM : |((y.1 : ℕ) : ℤ) - ((x.1 : ℕ) : ℤ)| ≤ (M : ℤ) - 1 := by
        rw [abs_le]; constructor <;> linarith [(by positivity : (0 : ℤ) ≤ ((x.1 : ℕ) : ℤ)),
          (by positivity : (0 : ℤ) ≤ ((y.1 : ℕ) : ℤ))]
      obtain ⟨j1, j2, j3⟩ := step_diff _ _ _ (sg x.2) _ (M : ℤ) (sg_cases _) hdabs hdM i1 i3
      refine ⟨j1, j2, ?_⟩
      calc _ ≤ (4 * (M : ℤ) - 1) * (2 * (4 * (M : ℤ) - 1) ^ t.length) := j3
        _ = 2 * ((4 * (M : ℤ) - 1) ^ t.length * (4 * (M : ℤ) - 1)) := by ring

/-- a nonempty reduced list has `G₁₀ ≠ 0` and `|G₁₀| ≤ 2(4M-1)^(len-1)` -/
lemma red_entry {M : ℕ} (hM : 1 ≤ M) (x : Ltr M) (t : List (Ltr M)) (hr : Red (x :: t)) :
    Gl (x :: t) 1 0 ≠ 0 ∧ |Gl (x :: t) 1 0| ≤ 2 * (4 * (M : ℤ) - 1) ^ t.length := by
  obtain ⟨h1, _, h3⟩ := pingpong hM x t hr
  have : (col (x :: t)).2 = Gl (x :: t) 1 0 := rfl
  rw [this] at h1 h3
  refine ⟨?_, h3⟩
  intro h0
  rw [h0, abs_zero] at h1
  exact absurd h1 (not_lt.mpr (abs_nonneg _))

end L6

namespace FH

open L5 L6
open scoped MatrixGroups

lemma sanovP_coe : ((sanovP : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Bm 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sanovP, Bm]

lemma sanovQ_coe : ((sanovQ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Am 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sanovQ, Am]

lemma sanovP_inv_coe : (((sanovP)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Bm (-1) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, sanovP_coe, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm]

lemma sanovP_zpow (j : ℤ) : (((sanovP ^ j) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Bm j := by
  induction j using Int.induction_on with
  | zero => simp [Bm_zero]
  | succ n ih =>
    rw [_root_.zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih, sanovP_coe, Bm_mul]
  | pred n ih =>
    rw [_root_.zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih, sanovP_inv_coe, Bm_mul]; ring_nf

lemma aGen_coe (j : ℤ) : ((aGen j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Tm j 1 := by
  unfold aGen Tm
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sanovP_zpow, sanovP_zpow,
    sanovQ_coe]

lemma aGen_inv_coe (j : ℤ) : (((aGen j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Tm j (-1) := by
  have h1 : (((aGen j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Tm j 1 = 1 := by
    rw [← aGen_coe, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : Tm j 1 * Tm j (-1) = 1 := by rw [Tm_add]; simp [Tm_zero]
  calc _ = (((aGen j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (Tm j 1 * Tm j (-1)) := by rw [h2, Matrix.mul_one]
    _ = Tm j (-1) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

variable {k : ℕ}

def phiZ (k : ℕ) : FreeGroup (Fin k) →* SL(2, ℤ) := FreeGroup.lift (fun i : Fin k => aGen ((i : ℕ) + 1 : ℤ))

def lsucc (y : Fin k × Bool) : Ltr (k + 1) := (y.1.succ, y.2)

lemma phiZ_mk (L : List (Fin k × Bool)) :
    ((phiZ k (FreeGroup.mk L) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Gl (L.map lsucc) := by
  unfold phiZ
  rw [FreeGroup.lift_mk]
  induction L with
  | nil => simp [Gl]
  | cons y L ih =>
    rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp only [Gl, List.map_cons, List.prod_cons, Tl, lsucc, Fin.val_succ]
    congr 1
    cases hy : y.2
    · simp only [cond_false, aGen_inv_coe, sg]; push_cast; rfl
    · simp only [cond_true, aGen_coe, sg]; push_cast; rfl

lemma red_of_isReduced : ∀ (L : List (Fin k × Bool)), FreeGroup.IsReduced L → Red (L.map lsucc)
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: t, h => by
    rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h
    refine ⟨?_, red_of_isReduced (y :: t) h.2⟩
    rintro ⟨h1, h2⟩
    apply h2
    simp only [lsucc] at h1 ⊢
    exact h.1 (Fin.succ_injective _ h1)

end FH

namespace FH

open L5 L6
open scoped MatrixGroups

lemma lift_aMod (k m : ℕ) [NeZero k] :
    FreeGroup.lift (aMod k m) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (modulus k m)))).comp (phiZ k) := by
  apply FreeGroup.ext_hom
  intro i
  simp [phiZ, aMod]

lemma lift_eq_one (k m : ℕ) [NeZero k] (hm : 1 ≤ m) (w : FreeGroup (Fin k))
    (hw : w.toWord.length ≤ 4 * m) (h : FreeGroup.lift (aMod k m) w = 1) : w = 1 := by
  by_contra hne
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  obtain ⟨x, t, hxt⟩ : ∃ x t, w.toWord = x :: t := by
    cases hc : w.toWord with
    | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp hc) hne
    | cons x t => exact ⟨x, t, rfl⟩
  have hred : Red (lsucc x :: t.map lsucc) := by
    have := red_of_isReduced w.toWord FreeGroup.isReduced_toWord
    rw [hxt, List.map_cons] at this
    exact this
  obtain ⟨h1, h2⟩ := red_entry (M := k + 1) (by omega) (lsucc x) (t.map lsucc) hred
  have hG : ((phiZ k w : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Gl (lsucc x :: t.map lsucc) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [phiZ_mk, hxt, List.map_cons]
  have hlift := congrArg (fun F : FreeGroup (Fin k) →* SLmod k m => F w) (lift_aMod k m)
  simp only [MonoidHom.comp_apply] at hlift
  rw [h] at hlift
  have he : ((Gl (lsucc x :: t.map lsucc) 1 0 : ℤ) : ZMod (modulus k m)) = 0 := by
    have := congrArg (fun g : SLmod k m => (g : Matrix (Fin 2) (Fin 2) (ZMod (modulus k m))) 1 0) hlift
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, hG] at this
    simpa using this.symm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  have htl : t.length ≤ 4 * m - 1 := by
    have := hw; rw [hxt] at this; simp at this; omega
  have hlen : (t.map lsucc).length = t.length := List.length_map _
  rw [hlen] at h2
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hb1 : (4 * ((k + 1 : ℕ) : ℤ) - 1) ≤ 16 * (k : ℤ) ^ 2 := by push_cast; nlinarith
  have hb0 : (0 : ℤ) ≤ 4 * ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; linarith
  have hp1 : (4 * ((k + 1 : ℕ) : ℤ) - 1) ^ t.length ≤ (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) := by
    calc _ ≤ (16 * (k : ℤ) ^ 2) ^ t.length := pow_le_pow_left₀ hb0 hb1 _
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith) htl
  have hmod : ((modulus k m : ℕ) : ℤ) = (16 * (k : ℤ) ^ 2) ^ (4 * m) := by
    unfold modulus; push_cast; ring
  have hp2 : (16 * (k : ℤ) ^ 2) ^ (4 * m) = (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) * (16 * (k : ℤ) ^ 2) := by
    rw [← pow_succ]; congr 1; omega
  have hpos : 0 < (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) := by positivity
  have h16 : (16 : ℤ) ≤ 16 * (k : ℤ) ^ 2 := by nlinarith
  have hA : (2 : ℤ) * (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) <
      (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) * (16 * (k : ℤ) ^ 2) := by nlinarith
  have hlt : |Gl (lsucc x :: t.map lsucc) 1 0| < ((modulus k m : ℕ) : ℤ) := by
    rw [hmod, hp2]
    calc |Gl (lsucc x :: t.map lsucc) 1 0| ≤ 2 * (4 * ((k + 1 : ℕ) : ℤ) - 1) ^ t.length := h2
      _ ≤ 2 * (16 * (k : ℤ) ^ 2) ^ (4 * m - 1) := by linarith
      _ < _ := hA
  exact h1 (Int.eq_zero_of_abs_lt_dvd he hlt)

end FH
namespace L6

/-- coordinatewise tensor product of a family of square matrices -/
def tens {r : ℕ} {τ : Type*} (Y : Fin r → Matrix τ τ ℂ) : Matrix (Fin r → τ) (Fin r → τ) ℂ :=
  fun a b => ∏ ν, Y ν (a ν) (b ν)

lemma tens_mul {r : ℕ} {τ : Type*} [Fintype τ] (Y Z : Fin r → Matrix τ τ ℂ) :
    tens Y * tens Z = tens (fun ν => Y ν * Z ν) := by
  ext a b
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.prod_mul_distrib]

lemma tens_one {r : ℕ} {τ : Type*} [DecidableEq τ] :
    tens (fun _ : Fin r => (1 : Matrix τ τ ℂ)) = 1 := by
  ext a b
  simp only [tens, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨ν, hν⟩ : ∃ ν, a ν ≠ b ν := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp [hν])

lemma tens_conjTranspose {r : ℕ} {τ : Type*} (Y : Fin r → Matrix τ τ ℂ) :
    (tens Y)ᴴ = tens (fun ν => (Y ν)ᴴ) := by
  ext a b
  simp [tens, Matrix.conjTranspose_apply, map_prod]

lemma tens_trace {r : ℕ} {τ : Type*} [Fintype τ] (Y : Fin r → Matrix τ τ ℂ) :
    (tens Y).trace = ∏ ν, (Y ν).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum]
  simp

lemma tens_listprod {r : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ] :
    ∀ (m : ℕ) (Y : Fin m → Fin r → Matrix τ τ ℂ),
    (List.ofFn fun ℓ => tens (Y ℓ)).prod = tens (fun ν => (List.ofFn fun ℓ => Y ℓ ν).prod) := by
  intro m
  induction m with
  | zero => intro Y; simp [tens_one]
  | succ m ih =>
    intro Y
    rw [List.ofFn_succ, List.prod_cons, ih (fun ℓ => Y ℓ.succ), tens_mul]
    congr 1
    funext ν
    rw [List.ofFn_succ, List.prod_cons]

/-- noncommutative multinomial expansion -/
lemma sum_pow_expand {X R : Type*} [Fintype X] [Ring R] (f : X → R) :
    ∀ m : ℕ, (∑ x, f x) ^ m = ∑ s : Fin m → X, (List.ofFn fun ℓ => f (s ℓ)).prod := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    simp [Fin.consEquiv, List.ofFn_succ]

lemma listprod_smul {R : Type*} [Ring R] [Algebra ℂ R] :
    ∀ (m : ℕ) (c : Fin m → ℂ) (X : Fin m → R),
    (List.ofFn fun ℓ => c ℓ • X ℓ).prod = (∏ ℓ, c ℓ) • (List.ofFn X).prod := by
  intro m
  induction m with
  | zero => intro c X; simp
  | succ m ih =>
    intro c X
    rw [List.ofFn_succ, List.prod_cons, ih (fun ℓ => c ℓ.succ) (fun ℓ => X ℓ.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, smul_mul_smul_comm, mul_smul]

end L6

namespace L6
/-! ## the auxiliary space of reduced words -/

def allL (M N : ℕ) : Finset (List (Ltr M)) :=
  (Finset.range (N + 1)).biUnion (fun n => Finset.univ.image (fun f : Fin n → Ltr M => List.ofFn f))

lemma mem_allL {M N : ℕ} (h : List (Ltr M)) : h ∈ allL M N ↔ h.length ≤ N := by
  simp only [allL, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn, f, rfl⟩; simp; omega
  · intro hl; exact ⟨h.length, by omega, h.get, List.ofFn_get h⟩

def decRedAux {M : ℕ} : (h : List (Ltr M)) → Decidable (Red h)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | x :: y :: t =>
    match decRedAux (y :: t) with
    | isTrue hr => if hc : Canc x y then isFalse (fun h => h.1 hc) else isTrue ⟨hc, hr⟩
    | isFalse hr => isFalse (fun h => hr h.2)

instance decRed {M : ℕ} : DecidablePred (@Red M) := decRedAux

def RLs (M N : ℕ) : Finset (List (Ltr M)) := (allL M N).filter Red

lemma mem_RLs {M N : ℕ} (h : List (Ltr M)) : h ∈ RLs M N ↔ h.length ≤ N ∧ Red h := by
  simp [RLs, mem_allL]

abbrev XS (M N : ℕ) := {h // h ∈ RLs M N}

def Vm {M N : ℕ} (i j : Fin M) : Matrix (XS M N) (XS M N) ℂ :=
  fun g h => if g.1 = push (i, false) (push (j, true) h.1) then 1 else 0

end L6

namespace L6

/-! ## Single-coordinate decomposition of `Vm` -/

section single

variable {M : ℕ}

lemma canc_eq (x y : Ltr M) (h : Canc x y) : y = (x.1, !x.2) := by
  obtain ⟨h1, h2⟩ := h
  apply Prod.ext
  · exact h1.symm
  · revert h2; cases x.2 <;> cases y.2 <;> simp

lemma push_inv (x : Ltr M) (h : List (Ltr M)) (hr : Red h) : push (x.1, !x.2) (push x h) = h := by
  cases h with
  | nil => simp [push, Canc]
  | cons y t =>
    by_cases hc : Canc x y
    · have hy : y = (x.1, !x.2) := canc_eq x y hc
      simp only [push, if_pos hc]
      cases t with
      | nil => simp [push, hy]
      | cons z t =>
        have hyz : ¬ Canc y z := hr.1
        have : ¬ Canc (x.1, !x.2) z := by rw [← hy]; exact hyz
        simp only [push, if_neg this, hy]
    · simp only [push, if_neg hc]
      have : Canc (x.1, !x.2) x := ⟨rfl, by cases x.2 <;> simp⟩
      simp [this]

def idx0 (z0 : Fin M) : List (Ltr M) → Fin M
  | x :: _ => x.1
  | [] => z0

def idx1 (z0 : Fin M) : List (Ltr M) → Fin M
  | _ :: y :: _ => y.1
  | _ => z0

/-- row label of an output word -/
def rac (z0 : Fin M) (c : Fin 4) (l : List (Ltr M)) : Fin M × Fin M :=
  if c = 1 then (idx0 z0 l, idx1 z0 l) else if c = 2 then (idx0 z0 l, z0) else (z0, z0)

/-- column label of an input word -/
def cbc (z0 : Fin M) (c : Fin 4) (l : List (Ltr M)) : Fin M × Fin M :=
  if c = 2 then (idx0 z0 l, z0) else if c = 3 then (idx0 z0 l, idx1 z0 l) else (z0, z0)

def rkc (z0 : Fin M) (c : Fin 4) (i j : Fin M) : Fin M × Fin M :=
  if c = 1 then (i, j) else if c = 2 then (i, z0) else (z0, z0)

def ckc (z0 : Fin M) (c : Fin 4) (i j : Fin M) : Fin M × Fin M :=
  if c = 2 then (j, z0) else if c = 3 then (j, i) else (z0, z0)

/-- shape relation between output `g` and input `h` -/
def shc (z0 : Fin M) (c : Fin 4) (g h : List (Ltr M)) : Prop :=
  if c = 0 then g = h
  else if c = 1 then g = (idx0 z0 g, false) :: (idx1 z0 g, true) :: h
  else if c = 2 then g = (idx0 z0 g, false) :: g.tail ∧ h = (idx0 z0 h, false) :: h.tail ∧ g.tail = h.tail
  else h = (idx0 z0 h, false) :: (idx1 z0 h, true) :: g

instance (z0 : Fin M) (c : Fin 4) (g h : List (Ltr M)) : Decidable (shc z0 c g h) := by
  unfold shc; infer_instance

/-- the four pieces: `c = 0` identity (for `i = j`), `c = 1,2,3` the three cancellation cases -/
def Zc {N : ℕ} (z0 : Fin M) (i j : Fin M) (c : Fin 4) : Matrix (XS M N) (XS M N) ℂ :=
  fun g h => (if (i = j ↔ c = 0) ∧ rkc z0 c i j = rac z0 c g.1 ∧ ckc z0 c i j = cbc z0 c h.1 then 1 else 0) *
    (if shc z0 c g.1 h.1 then 1 else 0)

open Classical in
lemma Zc_ne (z0 : Fin M) {N : ℕ} (i j : Fin M) (hij : i ≠ j) (g h : XS M N) :
    (Zc z0 i j 0 g h = 0) ∧
    (Zc z0 i j 1 g h = if g.1 = (i, false) :: (j, true) :: h.1 then 1 else 0) ∧
    (Zc z0 i j 2 g h = if ∃ m, g.1 = (i, false) :: m ∧ h.1 = (j, false) :: m then 1 else 0) ∧
    (Zc z0 i j 3 g h = if h.1 = (j, false) :: (i, true) :: g.1 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Zc, hij]
  · simp only [Zc, rkc, rac, ckc, cbc, shc]
    simp only [show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      if_true, if_false, hij, iff_false, not_false_eq_true, true_and, and_true]
    by_cases hg : g.1 = (i, false) :: (j, true) :: h.1
    · rw [if_pos hg]; rw [hg]; simp [idx0, idx1]
    · rw [if_neg hg]
      by_cases hk : (i, j) = (idx0 z0 g.1, idx1 z0 g.1)
      · rw [if_pos hk]
        have : ¬ (g.1 = (idx0 z0 g.1, false) :: (idx1 z0 g.1, true) :: h.1) := by
          rw [Prod.mk.injEq] at hk; rw [← hk.1, ← hk.2]; exact hg
        rw [if_neg this]; simp
      · rw [if_neg hk]; simp
  · simp only [Zc, rkc, rac, ckc, cbc, shc]
    simp only [show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      if_true, if_false, hij, iff_false, not_false_eq_true, true_and]
    by_cases hg : ∃ m, g.1 = (i, false) :: m ∧ h.1 = (j, false) :: m
    · rw [if_pos hg]; obtain ⟨m, h1, h2⟩ := hg; rw [h1, h2]; simp [idx0]
    · rw [if_neg hg]
      by_cases hk : (i, z0) = (idx0 z0 g.1, z0) ∧ (j, z0) = (idx0 z0 h.1, z0)
      · rw [if_pos hk]
        have : ¬ (g.1 = (idx0 z0 g.1, false) :: g.1.tail ∧ h.1 = (idx0 z0 h.1, false) :: h.1.tail ∧
            g.1.tail = h.1.tail) := by
          rintro ⟨e1, e2, e3⟩
          simp only [Prod.mk.injEq, and_true] at hk
          apply hg
          refine ⟨g.1.tail, ?_, ?_⟩
          · rw [hk.1]; exact e1
          · rw [hk.2, e3]; exact e2
        rw [if_neg this]; simp
      · rw [if_neg hk]; simp
  · simp only [Zc, rkc, rac, ckc, cbc, shc]
    simp only [show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      if_true, if_false, hij, iff_false, not_false_eq_true, true_and]
    by_cases hg : h.1 = (j, false) :: (i, true) :: g.1
    · rw [if_pos hg]; rw [hg]; simp [idx0, idx1]
    · rw [if_neg hg]
      by_cases hk : (j, i) = (idx0 z0 h.1, idx1 z0 h.1)
      · rw [if_pos hk]
        have : ¬ (h.1 = (idx0 z0 h.1, false) :: (idx1 z0 h.1, true) :: g.1) := by
          rw [Prod.mk.injEq] at hk; rw [← hk.1, ← hk.2]; exact hg
        rw [if_neg this]; simp
      · rw [if_neg hk]; simp

lemma Zc_eq (z0 : Fin M) {N : ℕ} (i : Fin M) (g h : XS M N) :
    Zc z0 i i 0 g h = (if g = h then 1 else 0) ∧ ∀ c : Fin 4, c ≠ 0 → Zc z0 i i c g h = 0 := by
  constructor
  · simp only [Zc, rkc, rac, ckc, cbc, shc]
    simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      if_true, if_false, iff_true, true_and, and_true]
    by_cases hgh : g = h
    · subst hgh; simp
    · rw [if_neg (fun e => hgh (Subtype.ext e)), if_neg hgh]; simp
  · intro c hc; simp [Zc, hc]

open Classical in
/-- `V_ij = ∑_c Z_ij^c` on reduced words -/
lemma Vm_decomp (z0 : Fin M) {N : ℕ} (i j : Fin M) : Vm (N := N) i j = ∑ c : Fin 4, Zc z0 i j c := by
  ext g h
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  have hgr : Red g.1 := ((mem_RLs _).mp g.2).2
  have hhr : Red h.1 := ((mem_RLs _).mp h.2).2
  by_cases hij : i = j
  · subst hij
    obtain ⟨e0, e⟩ := Zc_eq z0 i g h
    rw [e0, e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    simp only [Vm, add_zero]
    have := push_inv ((i, true) : Ltr M) h.1 hhr
    simp only [Bool.not_true] at this
    rw [this]
    by_cases hgh : g = h
    · subst hgh; simp
    · rw [if_neg (fun e => hgh (Subtype.ext e)), if_neg hgh]
  · obtain ⟨e0, e1, e2, e3⟩ := Zc_ne z0 i j hij g h
    rw [e0, e1, e2, e3, zero_add]
    simp only [Vm]
    -- case analysis on the input word
    have hc_ij : ¬ Canc ((i, false) : Ltr M) (j, true) := fun hc => hij hc.1
    rcases hh : h.1 with _ | ⟨y, t⟩
    · -- empty input
      simp [push, hc_ij]
    · by_cases hy : y = (j, false)
      · subst hy
        have hcj : Canc ((j, true) : Ltr M) (j, false) := ⟨rfl, by simp⟩
        have p1 : push ((j, true) : Ltr M) ((j, false) :: t) = t := by simp [push, hcj]
        rw [p1]
        -- g cannot start with (i,f),(j,t),(j,f)
        have n1 : ¬ g.1 = (i, false) :: (j, true) :: (j, false) :: t := by
          intro hg; have := hgr; rw [hg] at this; exact this.2.1 hcj
        rw [if_neg n1]
        rcases ht : t with _ | ⟨z, t'⟩
        · simp only [push]
          by_cases hg1 : g.1 = [(i, false)] <;> simp [hg1]
        · by_cases hz : z = (i, true)
          · subst hz
            have hci : Canc ((i, false) : Ltr M) (i, true) := ⟨rfl, by simp⟩
            have p2 : push ((i, false) : Ltr M) ((i, true) :: t') = t' := by simp [push, hci]
            rw [p2]
            have n2 : ¬ ∃ m, g.1 = (i, false) :: m ∧ (j, false) :: (i, true) :: t' = (j, false) :: m := by
              rintro ⟨m, hg, hm⟩
              simp only [List.cons.injEq, true_and] at hm
              have := hgr; rw [hg, ← hm] at this; exact this.1 hci
            rw [if_neg n2]
            by_cases hgt : g.1 = t'
            · rw [if_pos hgt, if_pos (by rw [hgt])]; simp
            · rw [if_neg hgt, if_neg (by intro e; simp only [List.cons.injEq, true_and] at e; exact hgt e.symm)]
              simp
          · have hnc : ¬ Canc ((i, false) : Ltr M) z := by
              intro hc
              apply hz
              have := canc_eq _ _ hc
              simpa using this
            have p2 : push ((i, false) : Ltr M) (z :: t') = (i, false) :: z :: t' := by simp [push, hnc]
            rw [p2]
            have n3 : ¬ (j, false) :: z :: t' = (j, false) :: (i, true) :: g.1 := by
              intro e; simp only [List.cons.injEq, true_and] at e; exact hz e.1
            rw [if_neg n3]
            by_cases hgz : g.1 = (i, false) :: z :: t'
            · rw [if_pos hgz, if_pos ⟨z :: t', hgz, rfl⟩]; simp
            · rw [if_neg hgz, if_neg]
              · simp
              · rintro ⟨m, hg, hm⟩
                simp only [List.cons.injEq, true_and] at hm
                exact hgz (by rw [hg, ← hm])
      · -- no cancellation with the input
        have hnc : ¬ Canc ((j, true) : Ltr M) y := by
          intro hc
          apply hy
          have := canc_eq _ _ hc
          simpa using this
        have p1 : push ((j, true) : Ltr M) (y :: t) = (j, true) :: y :: t := by simp [push, hnc]
        rw [p1]
        have p2 : push ((i, false) : Ltr M) ((j, true) :: y :: t) = (i, false) :: (j, true) :: y :: t := by
          simp [push, hc_ij]
        rw [p2]
        have n2 : ¬ ∃ m, g.1 = (i, false) :: m ∧ y :: t = (j, false) :: m := by
          rintro ⟨m, _, hm⟩; simp only [List.cons.injEq] at hm; exact hy hm.1
        have n3 : ¬ y :: t = (j, false) :: (i, true) :: g.1 := by
          intro e; simp only [List.cons.injEq] at e; exact hy e.1
        rw [if_neg n2, if_neg n3]
        simp

end single

end L6

namespace L6

/-! ## Euclidean norm of vectors -/

noncomputable def nrm {X : Type*} [Fintype X] (f : X → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 f : PiLp 2 (fun _ : X => ℂ))‖

lemma nrm_sq {X : Type*} [Fintype X] (f : X → ℂ) : nrm f ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  unfold nrm
  rw [PiLp.norm_sq_eq_of_L2]

lemma nrm_nonneg {X : Type*} [Fintype X] (f : X → ℂ) : 0 ≤ nrm f := norm_nonneg _

lemma nrm_sum {X ι : Type*} [Fintype X] (s : Finset ι) (f : ι → X → ℂ) :
    nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  unfold nrm
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma nrm_le_of_sq {X : Type*} [Fintype X] (f g : X → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∑ x, ‖f x‖ ^ 2 ≤ C ^ 2 * ∑ x, ‖g x‖ ^ 2) : nrm f ≤ C * nrm g := by
  rw [← nrm_sq, ← nrm_sq, ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hC (nrm_nonneg _)) h

/-! ## Block Hilbert–Schmidt bound -/

lemma sum_inj_le {X γ : Type*} [Fintype X] [Fintype γ] [DecidableEq γ] (S : Finset X) (k : X → γ)
    (hk : Set.InjOn k S) (f : γ → ℝ) (hf : ∀ c, 0 ≤ f c) :
    ∑ x ∈ S, f (k x) ≤ ∑ c, f c := by
  rw [← Finset.sum_image hk]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hf c)

lemma blockHS {X α β : Type*} [Fintype X] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (sh : X → X → Prop) [DecidableRel sh] (c : α → β → ℂ) (ra : X → α) (cb : X → β)
    (H2 : ∀ g h h', sh g h → sh g h' → cb h = cb h' → h = h')
    (H3 : ∀ g g' h, sh g h → sh g' h → ra g = ra g' → g = g')
    (v : X → ℂ) :
    ∑ g, ‖∑ h, (if sh g h then c (ra g) (cb h) else 0) * v h‖ ^ 2 ≤
      (∑ a, ∑ b, ‖c a b‖ ^ 2) * ∑ h, ‖v h‖ ^ 2 := by
  classical
  set ρ : α → ℝ := fun a => ∑ b, ‖c a b‖ ^ 2 with hρ
  have hρn : ∀ a, 0 ≤ ρ a := fun a => Finset.sum_nonneg (fun b _ => by positivity)
  have step1 : ∀ g, ‖∑ h, (if sh g h then c (ra g) (cb h) else 0) * v h‖ ^ 2 ≤
      ρ (ra g) * ∑ h, (if sh g h then ‖v h‖ ^ 2 else 0) := by
    intro g
    have e1 : ‖∑ h, (if sh g h then c (ra g) (cb h) else 0) * v h‖ ≤
        ∑ h, (if sh g h then ‖c (ra g) (cb h)‖ else 0) * (if sh g h then ‖v h‖ else 0) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_))
      split_ifs <;> simp
    have e2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun h => if sh g h then ‖c (ra g) (cb h)‖ else 0) (fun h => if sh g h then ‖v h‖ else 0)
    have e3 : ∑ h, (if sh g h then ‖c (ra g) (cb h)‖ else 0) ^ 2 ≤ ρ (ra g) := by
      have : ∑ h, (if sh g h then ‖c (ra g) (cb h)‖ else 0) ^ 2 =
          ∑ h ∈ Finset.univ.filter (fun h => sh g h), ‖c (ra g) (cb h)‖ ^ 2 := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro h _; split_ifs <;> simp
      rw [this]
      apply sum_inj_le _ cb _ (fun b => ‖c (ra g) b‖ ^ 2) (fun b => by positivity)
      intro h hh h' hh' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hh hh'
      exact H2 g h h' hh hh' e
    have e4 : ∑ h, (if sh g h then ‖v h‖ else 0) ^ 2 = ∑ h, (if sh g h then ‖v h‖ ^ 2 else 0) := by
      apply Finset.sum_congr rfl; intro h _; split_ifs <;> simp
    rw [e4] at e2
    have e5 : 0 ≤ ∑ h, (if sh g h then ‖c (ra g) (cb h)‖ else 0) * (if sh g h then ‖v h‖ else 0) :=
      Finset.sum_nonneg (fun h _ => by split_ifs <;> positivity)
    calc ‖∑ h, (if sh g h then c (ra g) (cb h) else 0) * v h‖ ^ 2
        ≤ (∑ h, (if sh g h then ‖c (ra g) (cb h)‖ else 0) * (if sh g h then ‖v h‖ else 0)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ ≤ _ := e2
      _ ≤ ρ (ra g) * ∑ h, (if sh g h then ‖v h‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_right e3 (Finset.sum_nonneg (fun h _ => by split_ifs <;> positivity))
  calc _ ≤ ∑ g, ρ (ra g) * ∑ h, (if sh g h then ‖v h‖ ^ 2 else 0) := Finset.sum_le_sum (fun g _ => step1 g)
    _ = ∑ h, ‖v h‖ ^ 2 * ∑ g, (if sh g h then ρ (ra g) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro g _
      split_ifs <;> ring
    _ ≤ ∑ h, ‖v h‖ ^ 2 * (∑ a, ρ a) := by
      apply Finset.sum_le_sum; intro h _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ∑ g, (if sh g h then ρ (ra g) else 0) = ∑ g ∈ Finset.univ.filter (fun g => sh g h), ρ (ra g) := by
        rw [Finset.sum_filter]
      rw [this]
      apply sum_inj_le _ ra _ ρ hρn
      intro g hg g' hg' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg hg'
      exact H3 g g' h hg hg' e
    _ = (∑ a, ∑ b, ‖c a b‖ ^ 2) * ∑ h, ‖v h‖ ^ 2 := by rw [← Finset.sum_mul]; ring

end L6

namespace L6

section bpi

variable {M N r : ℕ} (z0 : Fin M) (π : Fin r → Fin 4)

abbrev KK (M r : ℕ) := (Fin r → Fin M) × (Fin r → Fin M)

def comp (p : KK M r) : Prop := ∀ ν, (p.1 ν = p.2 ν ↔ π ν = 0)

instance (p : KK M r) : Decidable (comp π p) := by unfold comp; infer_instance

def rk (p : KK M r) : Fin r → Fin M × Fin M := fun ν => rkc z0 (π ν) (p.1 ν) (p.2 ν)
def ck (p : KK M r) : Fin r → Fin M × Fin M := fun ν => ckc z0 (π ν) (p.1 ν) (p.2 ν)
def ra (g : Fin r → XS M N) : Fin r → Fin M × Fin M := fun ν => rac z0 (π ν) (g ν).1
def cb (h : Fin r → XS M N) : Fin r → Fin M × Fin M := fun ν => cbc z0 (π ν) (h ν).1
def shR (g h : Fin r → XS M N) : Prop := ∀ ν, shc z0 (π ν) (g ν).1 (h ν).1

instance (g h : Fin r → XS M N) : Decidable (shR z0 π g h) := by unfold shR; infer_instance

def cpi (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (α β : Fin r → Fin M × Fin M) : ℂ :=
  ∑ p : KK M r, if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then W p.1 p.2 else 0

def Bpi (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    Matrix (Fin r → XS M N) (Fin r → XS M N) ℂ :=
  ∑ p : KK M r, W p.1 p.2 • tens (fun ν => Zc (N := N) z0 (p.1 ν) (p.2 ν) (π ν))

lemma Bpi_apply (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (g h : Fin r → XS M N) :
    Bpi z0 π W g h = if shR z0 π g h then cpi z0 π W (ra z0 π g) (cb z0 π h) else 0 := by
  simp only [Bpi, cpi, Matrix.sum_apply, Matrix.smul_apply, tens, Zc, smul_eq_mul]
  simp_rw [Finset.prod_mul_distrib, Fintype.prod_boole]
  have key : ∀ p : KK M r, (∀ ν, (p.1 ν = p.2 ν ↔ π ν = 0) ∧
      rkc z0 (π ν) (p.1 ν) (p.2 ν) = rac z0 (π ν) (g ν).1 ∧
      ckc z0 (π ν) (p.1 ν) (p.2 ν) = cbc z0 (π ν) (h ν).1) ↔
      (comp π p ∧ rk z0 π p = ra z0 π g ∧ ck z0 π p = cb z0 π h) := by
    intro p
    simp only [comp, rk, ra, ck, cb, funext_iff, forall_and]
  simp_rw [key]
  by_cases hs : shR z0 π g h
  · rw [if_pos hs]
    have : (∀ ν, shc z0 (π ν) (g ν).1 (h ν).1) := hs
    simp only [this, implies_true, forall_const, if_true, mul_one]
    apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
  · rw [if_neg hs]
    have : ¬ (∀ ν, shc z0 (π ν) (g ν).1 (h ν).1) := hs
    simp [this]

lemma shc_H2 (c : Fin 4) (g h h' : List (Ltr M)) (s1 : shc z0 c g h) (s2 : shc z0 c g h')
    (e : cbc z0 c h = cbc z0 c h') : h = h' := by
  fin_cases c <;> simp only [shc, cbc, Fin.isValue, Fin.reduceFinMk] at s1 s2 e ⊢
  · rw [← s1, ← s2]
  · simp at s1 s2 e
    rw [s1] at s2
    simp only [List.cons.injEq, true_and] at s2
    exact s2.2.2
  · simp at s1 s2 e
    obtain ⟨_, b1, c1⟩ := s1
    obtain ⟨_, b2, c2⟩ := s2
    rw [b1, b2, e, ← c1, ← c2]
  · simp at s1 s2 e
    rw [s1, s2, e.1, e.2]

lemma shc_H3 (c : Fin 4) (g g' h : List (Ltr M)) (s1 : shc z0 c g h) (s2 : shc z0 c g' h)
    (e : rac z0 c g = rac z0 c g') : g = g' := by
  fin_cases c <;> simp only [shc, rac, Fin.isValue, Fin.reduceFinMk] at s1 s2 e ⊢
  · rw [s1, s2]
  · simp at s1 s2 e
    rw [s1, s2, e.1, e.2]
  · simp at s1 s2 e
    obtain ⟨a1, _, c1⟩ := s1
    obtain ⟨a2, _, c2⟩ := s2
    rw [a1, a2, e, c1, c2]
  · simp at s1 s2 e
    rw [s1] at s2
    simp only [List.cons.injEq, true_and] at s2
    exact s2.2.2

def mult (π : Fin r → Fin 4) : ℝ := ∏ ν, (if π ν = 0 then (M : ℝ) else 1)

lemma fiber_card (α β : Fin r → Fin M × Fin M) :
    ((Finset.univ.filter (fun p : KK M r => comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β)).card : ℝ) ≤
      mult (M := M) π := by
  classical
  let T : Finset (Fin r → Fin M) :=
    Fintype.piFinset (fun ν => if π ν = 0 then Finset.univ else {z0})
  have hT : (T.card : ℝ) = mult (M := M) π := by
    simp only [T, Fintype.card_piFinset, mult]
    push_cast
    apply Finset.prod_congr rfl; intro ν _; split_ifs <;> simp
  rw [← hT]
  exact_mod_cast Finset.card_le_card_of_injOn (fun (p : KK M r) => fun ν => if π ν = 0 then p.1 ν else z0)
    (by
      intro p _
      simp only [T, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies]
      intro ν; split_ifs <;> simp)
    (by
      intro p hp p' hp' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
      obtain ⟨c1, r1, k1⟩ := hp
      obtain ⟨c2, r2, k2⟩ := hp'
      have r12 : rk z0 π p = rk z0 π p' := r1.trans r2.symm
      have k12 : ck z0 π p = ck z0 π p' := k1.trans k2.symm
      have hpt : ∀ ν, p.1 ν = p'.1 ν ∧ p.2 ν = p'.2 ν := by
        intro ν
        have rν := congrFun r12 ν
        have kν := congrFun k12 ν
        have eν := congrFun e ν
        simp only [rk, ck, rkc, ckc] at rν kν
        simp only at eν
        have cν := c1 ν
        have cν' := c2 ν
        rcases (show π ν = 0 ∨ π ν = 1 ∨ π ν = 2 ∨ π ν = 3 by omega) with h0 | h1 | h2 | h3
        · rw [if_pos h0, if_pos h0] at eν
          have a1 := cν.mpr h0
          have a2 := cν'.mpr h0
          exact ⟨eν, by rw [← a1, ← a2, eν]⟩
        · simp only [h1, if_true, Prod.mk.injEq] at rν
          exact rν
        · simp only [h2, show (2 : Fin 4) ≠ 1 by decide, if_true, if_false, Prod.mk.injEq] at rν kν
          exact ⟨rν.1, kν.1⟩
        · simp only [h3, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, if_true,
            if_false, Prod.mk.injEq] at kν
          exact ⟨kν.2, kν.1⟩
      exact Prod.ext (funext fun ν => (hpt ν).1) (funext fun ν => (hpt ν).2))

lemma cpi_bound (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    ∑ α, ∑ β, ‖cpi z0 π W α β‖ ^ 2 ≤
      mult (M := M) π * ∑ p : KK M r, (if comp π p then ‖W p.1 p.2‖ ^ 2 else 0) := by
  classical
  have hm : 0 ≤ mult (M := M) π := Finset.prod_nonneg (fun ν _ => by split_ifs <;> positivity)
  have step : ∀ α β, ‖cpi z0 π W α β‖ ^ 2 ≤ mult (M := M) π *
      ∑ p : KK M r, (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) := by
    intro α β
    set F := Finset.univ.filter (fun p : KK M r => comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β)
    have e1 : cpi z0 π W α β = ∑ p ∈ F, W p.1 p.2 := by
      simp only [cpi, F, Finset.sum_filter]
    have e2 : ∑ p : KK M r, (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) =
        ∑ p ∈ F, ‖W p.1 p.2‖ ^ 2 := by
      simp only [F, Finset.sum_filter]
    rw [e1, e2]
    calc ‖∑ p ∈ F, W p.1 p.2‖ ^ 2 ≤ (∑ p ∈ F, ‖W p.1 p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (F.card : ℝ) * ∑ p ∈ F, ‖W p.1 p.2‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ mult (M := M) π * ∑ p ∈ F, ‖W p.1 p.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (fiber_card z0 π α β) (Finset.sum_nonneg (fun _ _ => by positivity))
  have helper : ∀ p : KK M r, ∑ α, ∑ β,
      (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) =
      (if comp π p then ‖W p.1 p.2‖ ^ 2 else 0) := by
    intro p
    by_cases hc : comp π p
    · simp only [hc, true_and, if_true]
      rw [Finset.sum_eq_single (rk z0 π p)]
      · rw [Finset.sum_eq_single (ck z0 π p)]
        · simp
        · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
        · simp
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b _; rw [if_neg (fun h => ha h.1.symm)]
      · simp
    · simp [hc]
  calc _ ≤ ∑ α, ∑ β, mult (M := M) π *
        ∑ p : KK M r, (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) :=
        Finset.sum_le_sum (fun α _ => Finset.sum_le_sum (fun β _ => step α β))
    _ = mult (M := M) π * ∑ α, ∑ β,
        ∑ p : KK M r, (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) := by
      simp_rw [Finset.mul_sum]
    _ = mult (M := M) π * ∑ p : KK M r, ∑ α, ∑ β,
        (if comp π p ∧ rk z0 π p = α ∧ ck z0 π p = β then ‖W p.1 p.2‖ ^ 2 else 0) := by
      congr 1
      conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun p _ => helper p)

end bpi

end L6

namespace L6

section full

variable {M N r : ℕ}

lemma tens_sum {τ : Type*} (Y : Fin r → Fin 4 → Matrix τ τ ℂ) :
    tens (fun ν => ∑ c, Y ν c) = ∑ π : Fin r → Fin 4, tens (fun ν => Y ν (π ν)) := by
  ext a b
  simp only [tens, Matrix.sum_apply]
  rw [Finset.prod_univ_sum]
  simp

def Bfull (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    Matrix (Fin r → XS M N) (Fin r → XS M N) ℂ :=
  ∑ p : KK M r, W p.1 p.2 • tens (fun ν => Vm (N := N) (p.1 ν) (p.2 ν))

lemma Bfull_eq (z0 : Fin M) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    Bfull (N := N) W = ∑ π : Fin r → Fin 4, Bpi (N := N) z0 π W := by
  simp only [Bfull, Bpi]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.smul_sum]
  congr 1
  rw [← tens_sum]
  congr 1
  funext ν
  exact Vm_decomp z0 _ _

noncomputable def aa (π : Fin r → Fin 4) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) : ℝ :=
  ∑ p : KK M r, (if comp π p then ‖W p.1 p.2‖ ^ 2 else 0)

lemma aa_nonneg (π : Fin r → Fin 4) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) : 0 ≤ aa π W :=
  Finset.sum_nonneg (fun p _ => by split_ifs <;> positivity)

lemma mult_nonneg (π : Fin r → Fin 4) : 0 ≤ mult (M := M) π :=
  Finset.prod_nonneg (fun ν _ => by split_ifs <;> positivity)

lemma Bpi_norm (z0 : Fin M) (π : Fin r → Fin 4) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ)
    (v : (Fin r → XS M N) → ℂ) :
    nrm (Bpi (N := N) z0 π W *ᵥ v) ≤ (Real.sqrt (mult (M := M) π) * Real.sqrt (aa π W)) * nrm v := by
  apply nrm_le_of_sq _ _ _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mult_nonneg π), Real.sq_sqrt (aa_nonneg π W)]
  have hb := blockHS (shR z0 π) (cpi z0 π W) (ra z0 π) (cb z0 π)
    (fun g h h' s1 s2 e => funext fun ν => Subtype.ext (shc_H2 z0 (π ν) _ _ _ (s1 ν) (s2 ν) (congrFun e ν)))
    (fun g g' h s1 s2 e => funext fun ν => Subtype.ext (shc_H3 z0 (π ν) _ _ _ (s1 ν) (s2 ν) (congrFun e ν))) v
  have e : ∀ g, (Bpi (N := N) z0 π W *ᵥ v) g =
      ∑ h, (if shR z0 π g h then cpi z0 π W (ra z0 π g) (cb z0 π h) else 0) * v h := by
    intro g; simp only [Matrix.mulVec, dotProduct, Bpi_apply]
  simp_rw [e]
  refine hb.trans ?_
  apply mul_le_mul_of_nonneg_right (cpi_bound z0 π W) (Finset.sum_nonneg (fun _ _ => by positivity))

def wt (π : Fin r → Fin 4) : ℝ := ∏ ν, (if π ν = 0 then (1 : ℝ) else 3)

lemma wt_pos (π : Fin r → Fin 4) : 0 < wt π := Finset.prod_pos (fun ν _ => by split_ifs <;> norm_num)

lemma sum_mult_wt : ∑ π : Fin r → Fin 4, mult (M := M) π * wt π = ((M : ℝ) + 9) ^ r := by
  simp only [mult, wt, ← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (Fin 4)))
    (fun ν c => (if c = 0 then (M : ℝ) else 1) * (if c = 0 then 1 else 3))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [Fin.sum_univ_four]
  simp
  ring

lemma mult_wt_zero : mult (M := M) (fun _ : Fin r => (0 : Fin 4)) * wt (fun _ : Fin r => (0 : Fin 4)) = (M : ℝ) ^ r := by
  simp [mult, wt]

lemma sum_comp_wt (p : KK M r) : ∑ π : Fin r → Fin 4, (if comp π p then (1 : ℝ) else 0) / wt π = 1 := by
  have e : ∀ π : Fin r → Fin 4, (if comp π p then (1 : ℝ) else 0) / wt π =
      ∏ ν, ((if (p.1 ν = p.2 ν ↔ π ν = 0) then (1 : ℝ) else 0) * (if π ν = 0 then 1 else 1 / 3)) := by
    intro π
    rw [Finset.prod_mul_distrib, Fintype.prod_boole, div_eq_mul_inv, wt, ← Finset.prod_inv_distrib]
    congr 1
    · simp only [comp]; congr
    apply Finset.prod_congr rfl; intro ν _; split_ifs <;> norm_num
  simp_rw [e]
  have h := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (Fin 4)))
    (fun ν c => (if (p.1 ν = p.2 ν ↔ c = 0) then (1 : ℝ) else 0) * (if c = 0 then 1 else 1 / 3))
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  apply Finset.prod_eq_one; intro ν _
  simp only [Fin.sum_univ_four]
  by_cases h : p.1 ν = p.2 ν <;> simp [h] <;> norm_num

lemma sum_aa_wt (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    ∑ π : Fin r → Fin 4, aa π W / wt π = ∑ p : KK M r, ‖W p.1 p.2‖ ^ 2 := by
  have e : ∀ π : Fin r → Fin 4, aa π W / wt π =
      ∑ p : KK M r, ‖W p.1 p.2‖ ^ 2 * ((if comp π p then (1 : ℝ) else 0) / wt π) := by
    intro π
    rw [aa, Finset.sum_div]
    apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp [div_eq_mul_inv]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.mul_sum, sum_comp_wt, mul_one]

lemma aa_zero (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (hW : ∀ I, W I I = 0) :
    aa (fun _ : Fin r => (0 : Fin 4)) W = 0 := by
  apply Finset.sum_eq_zero; intro p _
  split_ifs with h
  · have : p.1 = p.2 := funext fun ν => (h ν).mpr rfl
    rw [this, hW]; simp
  · rfl

lemma sum_sqrt_bound (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (hW : ∀ I, W I I = 0) :
    ∑ π : Fin r → Fin 4, Real.sqrt (mult (M := M) π) * Real.sqrt (aa π W) ≤
      Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r) * Real.sqrt (∑ p : KK M r, ‖W p.1 p.2‖ ^ 2) := by
  set z : Fin r → Fin 4 := fun _ => 0
  have hsplit : ∑ π : Fin r → Fin 4, Real.sqrt (mult (M := M) π) * Real.sqrt (aa π W) =
      ∑ π ∈ Finset.univ.erase z, Real.sqrt (mult (M := M) π * wt π) * Real.sqrt (aa π W / wt π) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), aa_zero W hW, Real.sqrt_zero, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro π _
    have hw := wt_pos π
    rw [Real.sqrt_mul (mult_nonneg π), Real.sqrt_div' _ hw.le]
    field_simp
  rw [hsplit]
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun π => mul_nonneg (mult_nonneg π) (wt_pos π).le)
    (fun π => div_nonneg (aa_nonneg π W) (wt_pos π).le)).trans ?_
  apply mul_le_mul
  · apply Real.sqrt_le_sqrt
    have := Finset.add_sum_erase Finset.univ (fun π => mult (M := M) π * wt π) (Finset.mem_univ z)
    rw [sum_mult_wt] at this
    have hz : mult (M := M) z * wt z = (M : ℝ) ^ r := mult_wt_zero
    linarith
  · apply Real.sqrt_le_sqrt
    rw [← sum_aa_wt W]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun π _ _ => div_nonneg (aa_nonneg π W) (wt_pos π).le)
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

/-- the norm bound `‖B_r(W)‖ ≤ Δ_r ‖W‖₂` (61) -/
lemma Bfull_norm (z0 : Fin M) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (hW : ∀ I, W I I = 0)
    (v : (Fin r → XS M N) → ℂ) :
    nrm (Bfull (N := N) W *ᵥ v) ≤
      (Real.sqrt (((M : ℝ) + 9) ^ r - (M : ℝ) ^ r) * Real.sqrt (∑ p : KK M r, ‖W p.1 p.2‖ ^ 2)) * nrm v := by
  rw [Bfull_eq z0, Matrix.sum_mulVec]
  refine (nrm_sum _ _).trans ?_
  calc ∑ π, nrm (Bpi (N := N) z0 π W *ᵥ v)
      ≤ ∑ π : Fin r → Fin 4, (Real.sqrt (mult (M := M) π) * Real.sqrt (aa π W)) * nrm v :=
        Finset.sum_le_sum (fun π _ => Bpi_norm z0 π W v)
    _ = (∑ π : Fin r → Fin 4, Real.sqrt (mult (M := M) π) * Real.sqrt (aa π W)) * nrm v := by
        rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_sqrt_bound W hW) (nrm_nonneg v)

end full

end L6

namespace FH

open L6

variable {k : ℕ}

lemma isReduced_of_red : ∀ (L : List (Fin k × Bool)), Red L → FreeGroup.IsReduced L
  | [], _ => by simp [FreeGroup.IsReduced]
  | [x], _ => by simp [FreeGroup.IsReduced]
  | x :: y :: t, h => by
    rw [FreeGroup.IsReduced, List.isChain_cons_cons]
    refine ⟨?_, isReduced_of_red (y :: t) h.2⟩
    intro h1
    by_contra h2
    exact h.1 ⟨h1, h2⟩

lemma red_of_isReduced' : ∀ (L : List (Fin k × Bool)), FreeGroup.IsReduced L → Red L
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: t, h => by
    rw [FreeGroup.IsReduced, List.isChain_cons_cons] at h
    refine ⟨?_, red_of_isReduced' (y :: t) h.2⟩
    rintro ⟨h1, h2⟩
    exact h2 (h.1 h1)

lemma toWord_mk_red (L : List (Fin k × Bool)) (h : Red L) : (FreeGroup.mk L).toWord = L := by
  rw [FreeGroup.toWord_mk]
  exact (isReduced_of_red L h).reduce_eq

/-- the group element of a letter -/
def ofL (x : Fin k × Bool) : FreeGroup (Fin k) := if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

lemma mk_cons (x : Fin k × Bool) (L : List (Fin k × Bool)) : FreeGroup.mk (x :: L) = ofL x * FreeGroup.mk L := by
  rw [show x :: L = [x] ++ L from rfl, ← FreeGroup.mul_mk]
  congr 1
  obtain ⟨a, b⟩ := x
  cases b
  · simp [ofL, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp [ofL, FreeGroup.of]

lemma ofL_canc (x y : Fin k × Bool) (h : Canc x y) : ofL x * ofL y = 1 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only at h1 h2
  subst h1
  cases b <;> cases d <;> simp_all [ofL]

lemma mk_push (x : Fin k × Bool) (L : List (Fin k × Bool)) :
    FreeGroup.mk (push x L) = ofL x * FreeGroup.mk L := by
  cases L with
  | nil => simp [push, mk_cons]
  | cons y t =>
    simp only [push]
    split_ifs with hc
    · rw [mk_cons y t, ← mul_assoc, ofL_canc x y hc, one_mul]
    · rw [mk_cons]

/-- the generator word `x_{ij} = g_i⁻¹ g_j` -/
def xw (p : Fin k × Fin k) : FreeGroup (Fin k) := (FreeGroup.of p.1)⁻¹ * FreeGroup.of p.2

lemma mk_push2 (i j : Fin k) (L : List (Fin k × Bool)) :
    FreeGroup.mk (push (i, false) (push (j, true) L)) = xw (i, j) * FreeGroup.mk L := by
  rw [mk_push, mk_push, ← mul_assoc]
  simp [ofL, xw]

lemma Vm_ne_zero_iff {N : ℕ} (i j : Fin k) (G H : XS k N) :
    Vm (N := N) i j G H ≠ 0 ↔ FreeGroup.mk G.1 = xw (i, j) * FreeGroup.mk H.1 := by
  have hG : Red G.1 := ((mem_RLs _).mp G.2).2
  have hH : Red H.1 := ((mem_RLs _).mp H.2).2
  have hP : Red (push (i, false) (push (j, true) H.1)) := push_red _ _ (push_red _ _ hH)
  simp only [Vm]
  constructor
  · intro h
    by_contra hne
    apply h
    rw [if_neg]
    intro e; apply hne; rw [e, mk_push2]
  · intro h
    rw [if_pos]
    · exact one_ne_zero
    · rw [← mk_push2] at h
      have := congrArg FreeGroup.toWord h
      rwa [toWord_mk_red _ hG, toWord_mk_red _ hP] at this

lemma Vm_val {N : ℕ} (i j : Fin k) (G H : XS k N) :
    Vm (N := N) i j G H = if FreeGroup.mk G.1 = xw (i, j) * FreeGroup.mk H.1 then 1 else 0 := by
  by_cases h : FreeGroup.mk G.1 = xw (i, j) * FreeGroup.mk H.1
  · rw [if_pos h]
    have := (Vm_ne_zero_iff i j G H).mpr h
    simp only [Vm] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  · rw [if_neg h]
    by_contra hc
    exact h ((Vm_ne_zero_iff i j G H).mp hc)

lemma E_inj {N : ℕ} : Function.Injective (fun G : XS k N => FreeGroup.mk G.1) := by
  intro G G' e
  have hG : Red G.1 := ((mem_RLs _).mp G.2).2
  have hG' : Red G'.1 := ((mem_RLs _).mp G'.2).2
  have := congrArg FreeGroup.toWord e
  simp only at this
  rw [toWord_mk_red _ hG, toWord_mk_red _ hG'] at this
  exact Subtype.ext this

lemma mem_range_E {N : ℕ} (g : FreeGroup (Fin k)) (hg : g.toWord.length ≤ N) :
    ∃ G : XS k N, FreeGroup.mk G.1 = g := by
  have hr : Red g.toWord := red_of_isReduced' _ FreeGroup.isReduced_toWord
  exact ⟨⟨g.toWord, (mem_RLs _).mpr ⟨hg, hr⟩⟩, FreeGroup.mk_toWord⟩

end FH

namespace FH

open L6

variable {k : ℕ}

/-- the action of `T_{A,free}` on functions on the free group -/
def Tfun (A : Matrix (Fin k) (Fin k) ℂ) (u : FreeGroup (Fin k) → ℂ) (g : FreeGroup (Fin k)) : ℂ :=
  ∑ p : Fin k × Fin k, Aoff A p * u ((xw p)⁻¹ * g)

def W1 (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin 1 → Fin k) (Fin 1 → Fin k) ℂ :=
  fun I J => Aoff A (I 0, J 0)

lemma W1_diag (A : Matrix (Fin k) (Fin k) ℂ) (I : Fin 1 → Fin k) : W1 A I I = 0 := by
  simp [W1, Aoff]

lemma W1_sq (A : Matrix (Fin k) (Fin k) ℂ) :
    ∑ p : KK k 1, ‖W1 A p.1 p.2‖ ^ 2 = ∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2 := by
  let e : KK k 1 ≃ Fin k × Fin k := Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin k)) (Equiv.funUnique (Fin 1) (Fin k))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl; intro p _
  simp [W1, e, Equiv.funUnique]
  rfl

lemma Bfull_apply_one {N : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (u : FreeGroup (Fin k) → ℂ)
    (hu : ∀ h : FreeGroup (Fin k), u h ≠ 0 → h.toWord.length ≤ N) (G' : Fin 1 → XS k N) :
    (Bfull (N := N) (W1 A) *ᵥ (fun H' : Fin 1 → XS k N => u (FreeGroup.mk (H' 0).1))) G' =
      Tfun A u (FreeGroup.mk (G' 0).1) := by
  simp only [Matrix.mulVec, dotProduct, Bfull, Matrix.sum_apply, Matrix.smul_apply, tens, smul_eq_mul,
    Fin.prod_univ_one]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  let e : KK k 1 ≃ Fin k × Fin k := Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin k)) (Equiv.funUnique (Fin 1) (Fin k))
  rw [← e.symm.sum_comp]
  unfold Tfun
  apply Finset.sum_congr rfl; intro p _
  have hpe : (e.symm p).1 0 = p.1 ∧ (e.symm p).2 0 = p.2 := by simp [e, Equiv.funUnique]
  simp only [W1, hpe.1, hpe.2]
  have hAoff : Aoff A ((e.symm p).1 0, (e.symm p).2 0) = Aoff A p := by rw [hpe.1, hpe.2]
  rw [← (Equiv.funUnique (Fin 1) (XS k N)).symm.sum_comp]
  have hue : ∀ H : XS k N, ((Equiv.funUnique (Fin 1) (XS k N)).symm H) 0 = H := fun H => rfl
  simp only [hue]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Vm_val]
  simp only [Prod.mk.eta]
  set x := (xw p)⁻¹ * FreeGroup.mk (G' 0).1 with hx
  have hiff : ∀ H : XS k N, (FreeGroup.mk (G' 0).1 = xw p * FreeGroup.mk H.1) ↔ FreeGroup.mk H.1 = x := by
    intro H; rw [hx]; constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  by_cases hxr : ∃ H0 : XS k N, FreeGroup.mk H0.1 = x
  · obtain ⟨H0, hH0⟩ := hxr
    rw [Finset.sum_eq_single H0]
    · rw [if_pos ((hiff H0).mpr hH0), one_mul, hH0]
    · intro H _ hne
      rw [if_neg, zero_mul]
      intro h; apply hne; apply E_inj; simp only; rw [(hiff H).mp h, hH0]
    · simp
  · have hu0 : u x = 0 := by
      by_contra hne
      exact hxr (mem_range_E x (hu x hne))
    rw [hu0]
    apply Finset.sum_eq_zero; intro H _
    rw [if_neg, zero_mul]
    intro h; exact hxr ⟨H, (hiff H).mp h⟩

end FH

namespace FH

open L6

variable {k : ℕ}

lemma norm_xw (p : Fin k × Fin k) : (xw p).norm ≤ 2 := by
  unfold xw
  calc _ ≤ ((FreeGroup.of p.1)⁻¹).norm + (FreeGroup.of p.2).norm := FreeGroup.norm_mul_le _ _
    _ = 2 := by rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of, FreeGroup.norm_of]

/-- finite Haagerup bound -/
lemma finite_bound [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ) (u : FreeGroup (Fin k) → ℂ)
    (S : Finset (FreeGroup (Fin k))) (hu : ∀ h ∉ S, u h = 0) (N : ℕ)
    (hN : ∀ h ∈ S, h.toWord.length + 2 ≤ N) :
    (∀ g ∉ Finset.univ.image (fun G : XS k N => FreeGroup.mk G.1), Tfun A u g = 0) ∧
    ∑ g ∈ Finset.univ.image (fun G : XS k N => FreeGroup.mk G.1), ‖Tfun A u g‖ ^ 2 ≤
      9 * (∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2) * ∑ h ∈ S, ‖u h‖ ^ 2 := by
  set R := Finset.univ.image (fun G : XS k N => FreeGroup.mk G.1) with hR
  have hmemR : ∀ g : FreeGroup (Fin k), g.toWord.length ≤ N → g ∈ R := by
    intro g hg
    obtain ⟨G, hG⟩ := mem_range_E (N := N) g hg
    rw [hR, Finset.mem_image]; exact ⟨G, Finset.mem_univ _, hG⟩
  have hSR : ∀ h ∈ S, h ∈ R := fun h hh => hmemR h (by have := hN h hh; omega)
  have hu' : ∀ h : FreeGroup (Fin k), u h ≠ 0 → h.toWord.length ≤ N := by
    intro h hne
    by_contra hc
    have : h ∈ S := by by_contra hs; exact hne (hu h hs)
    have := hN h this; omega
  constructor
  · intro g hg
    unfold Tfun
    apply Finset.sum_eq_zero; intro p _
    by_cases h0 : u ((xw p)⁻¹ * g) = 0
    · rw [h0, mul_zero]
    · exfalso; apply hg
      have hS : (xw p)⁻¹ * g ∈ S := by by_contra hs; exact h0 (hu _ hs)
      apply hmemR
      have e : g = xw p * ((xw p)⁻¹ * g) := by simp
      have h1 : g.norm ≤ (xw p).norm + ((xw p)⁻¹ * g).norm := by
        conv_lhs => rw [e]
        exact FreeGroup.norm_mul_le _ _
      have h2 := norm_xw p
      have h3 := hN _ hS
      unfold FreeGroup.norm at h1 h2
      omega
  · have hk1 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    set z0 : Fin k := ⟨0, hk1⟩
    set v : (Fin 1 → XS k N) → ℂ := fun H' => u (FreeGroup.mk (H' 0).1) with hv
    have hB := Bfull_norm (N := N) z0 (W1 A) (W1_diag A) v
    rw [W1_sq] at hB
    have h9 : Real.sqrt (((k : ℝ) + 9) ^ 1 - (k : ℝ) ^ 1) = 3 := by
      rw [pow_one, pow_one, show (k : ℝ) + 9 - k = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [h9] at hB
    have hsq := pow_le_pow_left₀ (nrm_nonneg _) hB 2
    rw [nrm_sq, mul_pow, mul_pow, nrm_sq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))] at hsq
    -- left side
    have hL : ∑ g ∈ R, ‖Tfun A u g‖ ^ 2 =
        ∑ G' : Fin 1 → XS k N, ‖(Bfull (N := N) (W1 A) *ᵥ v) G'‖ ^ 2 := by
      rw [hR, Finset.sum_image (fun G _ G' _ e => E_inj e)]
      rw [← (Equiv.funUnique (Fin 1) (XS k N)).symm.sum_comp]
      apply Finset.sum_congr rfl; intro G _
      rw [hv, Bfull_apply_one A u hu']
      rfl
    have hRv : ∑ H' : Fin 1 → XS k N, ‖v H'‖ ^ 2 = ∑ h ∈ S, ‖u h‖ ^ 2 := by
      rw [← (Equiv.funUnique (Fin 1) (XS k N)).symm.sum_comp]
      have e1 : ∑ G : XS k N, ‖v ((Equiv.funUnique (Fin 1) (XS k N)).symm G)‖ ^ 2 =
          ∑ g ∈ R, ‖u g‖ ^ 2 := by
        rw [hR, Finset.sum_image (fun G _ G' _ e => E_inj e)]
        rfl
      rw [e1]
      symm
      apply Finset.sum_subset hSR
      intro h _ hh; rw [hu h hh]; simp
    rw [hL, ← hRv]
    calc _ ≤ 3 ^ 2 * (∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2) * ∑ H' : Fin 1 → XS k N, ‖v H'‖ ^ 2 := hsq
      _ = _ := by ring

end FH

namespace FH

open L6

variable {k : ℕ}

lemma TAfree_apply (A : Matrix (Fin k) (Fin k) ℂ) (f : L2 (FreeGroup (Fin k))) (g : FreeGroup (Fin k)) :
    (TAfree A f) g = Tfun A f g := by
  rw [TAfree_eq, ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  unfold Tfun
  apply Finset.sum_congr rfl; intro p _
  rw [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, leftReg_apply, smul_eq_mul]
  rfl

lemma norm_sq_L2 {Γ : Type*} (F : L2 Γ) : ‖F‖ ^ 2 = ∑' g, ‖F g‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) F
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

lemma fS_apply {Γ : Type*} [DecidableEq Γ] (f : L2 Γ) (S : Finset Γ) (g : Γ) :
    (∑ i ∈ S, lp.single 2 i (f i) : L2 Γ) g = if g ∈ S then f g else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hg : g ∈ S
  · rw [if_pos hg, Finset.sum_eq_single g]
    · rw [lp.single_apply]; simp
    · intro b _ hb; rw [lp.single_apply]; simp [Pi.single_apply, Ne.symm hb]
    · intro h; exact absurd hg h
  · rw [if_neg hg]
    apply Finset.sum_eq_zero; intro b hb
    rw [lp.single_apply]
    have : g ≠ b := fun e => hg (e ▸ hb)
    simp [Pi.single_apply, this]

lemma TAfree_bound [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ) (f : L2 (FreeGroup (Fin k))) :
    ‖TAfree A f‖ ≤ 3 * Real.sqrt (∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2) * ‖f‖ := by
  classical
  set c2 := ∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2 with hc2
  have hc2n : 0 ≤ c2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : 0 ≤ 3 * Real.sqrt c2 * ‖f‖ := by positivity
  -- bound for finite truncations
  have hfin : ∀ S : Finset (FreeGroup (Fin k)),
      ‖TAfree A (∑ i ∈ S, lp.single 2 i (f i))‖ ≤ 3 * Real.sqrt c2 * ‖f‖ := by
    intro S
    set fS : L2 (FreeGroup (Fin k)) := ∑ i ∈ S, lp.single 2 i (f i) with hfS
    set N := S.sup (fun h => h.toWord.length) + 2 with hN
    have hNb : ∀ h ∈ S, h.toWord.length + 2 ≤ N := by
      intro h hh
      have := Finset.le_sup (f := fun h : FreeGroup (Fin k) => h.toWord.length) hh
      omega
    have hu : ∀ h ∉ S, (fS : FreeGroup (Fin k) → ℂ) h = 0 := by
      intro h hh; rw [hfS, fS_apply, if_neg hh]
    obtain ⟨hvan, hbd⟩ := finite_bound A fS S hu N hNb
    have h1 : ‖TAfree A fS‖ ^ 2 ≤ 9 * c2 * ‖f‖ ^ 2 := by
      rw [norm_sq_L2]
      rw [tsum_eq_sum (s := Finset.univ.image (fun G : XS k N => FreeGroup.mk G.1))]
      · simp_rw [TAfree_apply]
        refine hbd.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e1 : ∑ h ∈ S, ‖(fS : FreeGroup (Fin k) → ℂ) h‖ ^ 2 = ∑ h ∈ S, ‖f h‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro h hh; rw [hfS, fS_apply, if_pos hh]
        rw [e1, norm_sq_L2]
        have hsum : Summable (fun h => ‖f h‖ ^ 2) := by
          have := (lp.memℓp f).summable (p := (2 : ℝ≥0∞)) (by norm_num)
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
        exact hsum.sum_le_tsum S (fun _ _ => by positivity)
      · intro g hg
        rw [TAfree_apply, hvan g hg, norm_zero]; norm_num
    have h2 : (3 * Real.sqrt c2 * ‖f‖) ^ 2 = 9 * c2 * ‖f‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hc2n]; ring
    rw [← h2] at h1
    exact le_of_pow_le_pow_left₀ (by norm_num) hC h1
  -- pass to the limit
  have hs := lp.hasSum_single (E := fun _ : FreeGroup (Fin k) => ℂ) (p := (2 : ℝ≥0∞)) (by norm_num) f
  have ht : Filter.Tendsto (fun S : Finset (FreeGroup (Fin k)) => ‖TAfree A (∑ i ∈ S, lp.single 2 i (f i))‖)
      Filter.atTop (nhds ‖TAfree A f‖) :=
    (continuous_norm.tendsto _).comp ((TAfree A).continuous.tendsto f |>.comp hs)
  exact le_of_tendsto' ht hfin

end FH

namespace FH

open L6

variable {k : ℕ}

lemma norm_wf : ∀ (n : ℕ) (s : Fin n → Fin k × Fin k), (wf s).norm ≤ 2 * n := by
  intro n
  induction n with
  | zero => intro s; simp [wf, FreeGroup.norm_one]
  | succ n ih =>
    intro s
    have e : wf s = xw (s 0) * wf (fun ℓ => s ℓ.succ) := by
      simp [wf, xw, List.ofFn_succ]
    rw [e]
    calc _ ≤ (xw (s 0)).norm + (wf (fun ℓ => s ℓ.succ)).norm := FreeGroup.norm_mul_le _ _
      _ ≤ 2 + 2 * n := add_le_add (norm_xw _) (ih _)
      _ = 2 * (n + 1) := by ring

lemma moment_matching (m : ℕ) [NeZero k] (hm : 1 ≤ m) (A : Matrix (Fin k) (Fin k) ℂ) :
    ntr (TA k m A ^ (2 * m)) = tauFree (TAfree A ^ (2 * m)) := by
  classical
  rw [ntr_pow, tauFree_pow]
  apply Finset.sum_congr rfl; intro s _
  congr 1
  rw [wG_eq]
  have hlen : (wf s).toWord.length ≤ 4 * m := by
    have := norm_wf (2 * m) s
    unfold FreeGroup.norm at this; omega
  by_cases h : wf s = 1
  · rw [if_pos h, if_pos (by rw [h, map_one])]
  · rw [if_neg h, if_neg (fun h' => h (lift_eq_one k m hm (wf s) hlen h'))]

lemma xw_inv (p : Fin k × Fin k) : (xw p)⁻¹ = xw (p.2, p.1) := by
  simp [xw]

lemma TAfree_selfadj (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) : star (TAfree A) = TAfree A := by
  have hinv : ∀ p : Fin k × Fin k, ((FreeGroup.of p.1)⁻¹ * FreeGroup.of p.2)⁻¹ =
      (FreeGroup.of p.2)⁻¹ * FreeGroup.of p.1 := by intro p; simp
  rw [TAfree_eq, star_sum]
  simp_rw [star_smul, star_leftReg, hinv]
  rw [← (Equiv.prodComm (Fin k) (Fin k)).sum_comp]
  apply Finset.sum_congr rfl; intro p _
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.mk.eta]
  congr 1
  simp only [Aoff, Prod.swap]
  by_cases h : p.1 = p.2
  · rw [if_pos h.symm, if_pos h]; simp
  · rw [if_neg (Ne.symm h), if_neg h]
    have := congrFun (congrFun hA p.1) p.2
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]

lemma norm_basisVec {Γ : Type*} (h : Γ) : ‖basisVec h‖ = 1 := by
  classical
  unfold basisVec
  rw [lp.norm_single (by norm_num)]
  simp

lemma tau_le_norm (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (m : ℕ) :
    tauFree (TAfree A ^ (2 * m)) = ((‖(TAfree A ^ m) (basisVec 1)‖ ^ 2 : ℝ) : ℂ) ∧
      ‖(TAfree A ^ m) (basisVec 1)‖ ^ 2 ≤ ‖TAfree A ^ (2 * m)‖ := by
  set T := TAfree A
  have hT : star T = T := TAfree_selfadj A hA
  have hsq : T ^ (2 * m) = star (T ^ m) * T ^ m := by
    rw [star_pow, hT, ← pow_add]; ring_nf
  constructor
  · unfold tauFree
    rw [hsq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  · rw [hsq, ContinuousLinearMap.star_eq_adjoint]
    rw [show (ContinuousLinearMap.adjoint (T ^ m)) * T ^ m =
      (ContinuousLinearMap.adjoint (T ^ m)).comp (T ^ m) from rfl,
      ContinuousLinearMap.norm_adjoint_comp_self, ← sq]
    have := (T ^ m).le_opNorm (basisVec 1)
    rw [norm_basisVec, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

end FH

namespace FH

lemma Aoff_sq_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2 ≤ hsNorm A ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))),
    ← Fintype.sum_prod_type']
  apply Finset.sum_le_sum; intro p _
  simp only [Aoff]
  split_ifs <;> simp

end FH

open FH in
/-- **Lemma 3.1** (moment matching), Shou–Gorshkov, arXiv:2609.23946v2, p. 7. -/
theorem solution (k m : ℕ) [NeZero k] (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) (hA1 : hsNorm A = 1) :
    ntr (TA k m A ^ (2 * m)) = tauFree (TAfree A ^ (2 * m)) ∧
    tauFree (TAfree A ^ (2 * m)) ≤ ((‖TAfree A ^ (2 * m)‖ : ℝ) : ℂ) ∧
    ‖TAfree A ^ (2 * m)‖ ≤ 3 ^ (2 * m) := by
  refine ⟨moment_matching m hm A, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := tau_le_norm A hA m
    rw [h1]
    exact_mod_cast h2
  · have hc : Real.sqrt (∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt (hsNorm A ^ 2) by rw [hA1]; simp]
      exact Real.sqrt_le_sqrt (Aoff_sq_le A)
    have hT : ‖TAfree A‖ ≤ 3 := by
      have h0 : 0 ≤ 3 * Real.sqrt (∑ p : Fin k × Fin k, ‖Aoff A p‖ ^ 2) := by positivity
      have := ContinuousLinearMap.opNorm_le_bound (TAfree A) h0 (fun f => TAfree_bound A f)
      linarith
    calc ‖TAfree A ^ (2 * m)‖ ≤ ‖TAfree A‖ ^ (2 * m) := norm_pow_le' _ (by omega)
      _ ≤ 3 ^ (2 * m) := pow_le_pow_left₀ (norm_nonneg _) hT _
