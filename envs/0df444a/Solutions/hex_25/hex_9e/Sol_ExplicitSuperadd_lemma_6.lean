-- Prove2me | solution 1 for ExplicitSuperadd.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:07:18.427249+00:00
-- url     : https://prove2.me/submissions/a0c8c0e5-4543-4df0-807d-602f419cca8f

import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open ExplicitSuperadd
open Matrix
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
namespace L5

variable {Q : ℕ} [NeZero Q]

def phi (G : Matrix (Fin 2) (Fin 2) ℤ) (y : ZMod Q × ZMod Q) : ZMod Q × ZMod Q :=
  ((G 0 0 : ZMod Q) * y.1 + (G 0 1 : ZMod Q) * y.2, (G 1 0 : ZMod Q) * y.1 + (G 1 1 : ZMod Q) * y.2)

lemma phi_mul (G H : Matrix (Fin 2) (Fin 2) ℤ) (y : ZMod Q × ZMod Q) :
    phi (G * H) y = phi G (phi H y) := by
  simp only [phi, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ext <;> simp <;> ring

lemma phi_one (y : ZMod Q × ZMod Q) : phi (1 : Matrix (Fin 2) (Fin 2) ℤ) y = y := by
  simp [phi, Matrix.one_apply]

def P (G : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = phi G y then 1 else 0

lemma P_mul (G H : Matrix (Fin 2) (Fin 2) ℤ) : (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) * P H = P (G * H) := by
  ext x z
  simp only [Matrix.mul_apply, P, phi_mul]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (phi H z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma P_one : (P (1 : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (ZMod Q × ZMod Q) _ ℂ) = 1 := by
  ext x y
  simp [P, phi_one, Matrix.one_apply]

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

lemma Bm_pow (n : ℕ) (a : ℤ) : Bm a ^ n = Bm (n * a) := by
  induction n with
  | zero => simp [Bm_zero]
  | succ n ih => rw [pow_succ, ih, Bm_mul]; congr 1; push_cast; ring

lemma addBA_eq : addBA Q = P (Bm 1) := by
  ext x y
  simp only [addBA, P, phi, Bm]
  simp

lemma addAB_eq : addAB Q = P (Am 1) := by
  ext x y
  simp only [addAB, P, phi, Am]
  simp [add_comm]

lemma addBAInv_eq : addBAInv Q = P (Bm (-1)) := by
  ext x y
  simp only [addBAInv, P, phi, Bm]
  simp [sub_eq_add_neg]

lemma P_pow (G : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ) ^ n = P (G ^ n) := by
  induction n with
  | zero => simp [P_one]
  | succ n ih => rw [pow_succ, ih, P_mul, pow_succ]

def Tm (w e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := Bm w * Am e * Bm (-w)

lemma Tadd_eq (M : ℕ) (i : Fin M) : Tadd Q M i = P (Tm i 1) := by
  rw [Tadd, addBA_eq, addAB_eq, addBAInv_eq, P_pow, P_pow, P_mul, P_mul, Bm_pow, Bm_pow, Tm]
  congr 2 <;> congr 1 <;> ring

lemma Tm_mul_inv (w : ℤ) : Tm w 1 * Tm w (-1) = 1 := by
  simp only [Tm]
  rw [show Bm w * Am 1 * Bm (-w) * (Bm w * Am (-1) * Bm (-w)) =
    Bm w * Am 1 * (Bm (-w) * Bm w) * Am (-1) * Bm (-w) by simp only [Matrix.mul_assoc]]
  rw [Bm_mul, neg_add_cancel, Bm_zero, Matrix.mul_one, Matrix.mul_assoc (Bm w), Am_mul,
    add_neg_cancel, Am_zero, Matrix.mul_one, Bm_mul, add_neg_cancel, Bm_zero]

lemma Tadd_zpow (M : ℕ) (i : Fin M) (ε : ℤˣ) :
    Tadd Q M i ^ ((ε : ℤ)) = P (Tm i (ε : ℤ)) := by
  rcases Int.units_eq_one_or ε with h | h
  · subst h; simp [Tadd_eq]
  · subst h
    rw [Units.val_neg, Units.val_one, Matrix.zpow_neg_one, Tadd_eq]
    apply Matrix.inv_eq_right_inv
    rw [P_mul, Tm_mul_inv, P_one]

lemma wordProd_eq (M : ℕ) : ∀ (m : ℕ) (w : Fin m → Fin M) (ε : Fin m → ℤˣ),
    wordProd (Q := Q) w ε = P (List.ofFn (fun j => Tm (w j) (ε j : ℤ))).prod := by
  intro m
  induction m with
  | zero => intro w ε; simp [wordProd, P_one]
  | succ m ih =>
    intro w ε
    rw [wordProd, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← P_mul,
      Tadd_zpow]
    congr 1
    exact ih (fun j => w j.succ) (fun j => ε j.succ)

lemma trace_P (G : Matrix (Fin 2) (Fin 2) ℤ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ).trace =
      ((Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y)).card : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, P]
  rw [Finset.sum_boole]

lemma trace_conj (G : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ) :
    (P G : Matrix (ZMod Q × ZMod Q) _ ℂ).trace = (P (Bm (-s) * G * Bm s) : Matrix (ZMod Q × ZMod Q) _ ℂ).trace := by
  rw [← P_mul, ← P_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, P_mul (Bm s), Bm_mul,
    add_neg_cancel, Bm_zero, P_one, Matrix.one_mul]

lemma ker_card (e : ℤ) (he : (e : ZMod Q) ≠ 0) :
    (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card ≤ e.natAbs := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hn0 : 0 < e.natAbs := Int.natAbs_pos.mpr he0
  have key : ∀ t : ZMod Q, (e : ZMod Q) * t = 0 → Q ∣ e.natAbs * t.val := by
    intro t ht
    have h1 : ((e * (t.val : ℤ) : ℤ) : ZMod Q) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]; exact ht
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : ((Q : ℤ)).natAbs ∣ (e * (t.val : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    exact h2
  calc (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card
      ≤ (Finset.range e.natAbs).card := by
        apply Finset.card_le_card_of_injOn (fun t => e.natAbs * t.val / Q)
        · intro t ht
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hQ]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) hn0
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht₁ ht₂
          have d1 := key t₁ ht₁
          have d2 := key t₂ ht₂
          have h3 : e.natAbs * t₁.val = e.natAbs * t₂.val := by
            have := congrArg (· * Q) heq
            simp only at this
            rwa [Nat.div_mul_cancel d1, Nat.div_mul_cancel d2] at this
          exact ZMod.val_injective Q (Nat.eq_of_mul_eq_mul_left hn0 h3)
    _ = e.natAbs := Finset.card_range _

lemma coset_card (e : ℤ) (he : (e : ZMod Q) ≠ 0) (c : ZMod Q) :
    (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c)).card ≤ e.natAbs := by
  by_cases hne : ∃ t₀ : ZMod Q, (e : ZMod Q) * t₀ = c
  · obtain ⟨t₀, ht₀⟩ := hne
    calc (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c)).card
        ≤ (Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = 0)).card := by
          apply Finset.card_le_card_of_injOn (fun t => t - t₀)
          · intro t ht
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
            rw [mul_sub, ht, ht₀, sub_self]
          · intro t₁ _ t₂ _ heq
            simpa using heq
      _ ≤ e.natAbs := ker_card e he
  · push_neg at hne
    have : Finset.univ.filter (fun t : ZMod Q => (e : ZMod Q) * t = c) = ∅ := by
      ext t; simp [hne t]
    rw [this]; simp

lemma fix_card (G : Matrix (Fin 2) (Fin 2) ℤ) (r c : Fin 2)
    (h : (((G - 1) r c : ℤ) : ZMod Q) ≠ 0) :
    (Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y)).card ≤
      Q * ((G - 1) r c).natAbs := by
  set a := G - 1 with ha
  have hrow : ∀ y : ZMod Q × ZMod Q, y = phi G y →
      ((a r 0 : ℤ) : ZMod Q) * y.1 + ((a r 1 : ℤ) : ZMod Q) * y.2 = 0 := by
    intro y hy
    have h1 := congrArg Prod.fst hy
    have h2 := congrArg Prod.snd hy
    simp only [phi] at h1 h2
    have r0 : ((a 0 0 : ℤ) : ZMod Q) * y.1 + ((a 0 1 : ℤ) : ZMod Q) * y.2 = 0 := by
      simp only [ha, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Int.cast_sub, Int.cast_one, sub_zero,
        Int.cast_zero]
      linear_combination -h1
    have r1 : ((a 1 0 : ℤ) : ZMod Q) * y.1 + ((a 1 1 : ℤ) : ZMod Q) * y.2 = 0 := by
      simp only [ha, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Int.cast_sub, Int.cast_one, sub_zero,
        Int.cast_zero]
      linear_combination -h2
    fin_cases r
    · exact r0
    · exact r1
  have hsub : Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y) ⊆
      Finset.univ.filter (fun y : ZMod Q × ZMod Q =>
        ((a r 0 : ℤ) : ZMod Q) * y.1 + ((a r 1 : ℤ) : ZMod Q) * y.2 = 0) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hrow y hy
  refine (Finset.card_le_card hsub).trans ?_
  fin_cases c
  · -- solve for the first coordinate
    have h0 : ((a r 0 : ℤ) : ZMod Q) ≠ 0 := h
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    calc ∑ y2 : ZMod Q, ∑ y1 : ZMod Q,
          (if ((a r 0 : ℤ) : ZMod Q) * y1 + ((a r 1 : ℤ) : ZMod Q) * y2 = 0 then 1 else 0)
        ≤ ∑ _y2 : ZMod Q, (a r 0).natAbs := by
          apply Finset.sum_le_sum
          intro y2 _
          rw [← Finset.card_filter]
          have := coset_card (a r 0) h0 (-(((a r 1 : ℤ) : ZMod Q) * y2))
          refine le_trans (Finset.card_le_card ?_) this
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          linear_combination ht
      _ = Q * (a r 0).natAbs := by simp [ZMod.card]
  · have h1 : ((a r 1 : ℤ) : ZMod Q) ≠ 0 := h
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ y1 : ZMod Q, ∑ y2 : ZMod Q,
          (if ((a r 0 : ℤ) : ZMod Q) * y1 + ((a r 1 : ℤ) : ZMod Q) * y2 = 0 then 1 else 0)
        ≤ ∑ _y1 : ZMod Q, (a r 1).natAbs := by
          apply Finset.sum_le_sum
          intro y1 _
          rw [← Finset.card_filter]
          have := coset_card (a r 1) h1 (-(((a r 0 : ℤ) : ZMod Q) * y1))
          refine le_trans (Finset.card_le_card ?_) this
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          linear_combination ht
      _ = Q * (a r 1).natAbs := by simp [ZMod.card]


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

namespace L6

open L5

/-! ## complex side: the coordinate words -/

section coord

variable {M : ℕ} {Q : ℕ} [NeZero Q]

lemma P_conjT (G G' : Matrix (Fin 2) (Fin 2) ℤ) (h1 : G * G' = 1) (h2 : G' * G = 1) :
    (P (Q := Q) G)ᴴ = P G' := by
  ext x y
  simp only [Matrix.conjTranspose_apply, P]
  have key : (y = phi G x) ↔ (x = phi G' y) := by
    constructor
    · intro h; rw [h, ← phi_mul, h2, phi_one]
    · intro h; rw [h, ← phi_mul, h1, phi_one]
  by_cases hy : y = phi G x
  · rw [if_pos hy, if_pos (key.mp hy)]; simp
  · rw [if_neg hy, if_neg (fun h => hy (key.mpr h))]; simp

lemma Tadd_conjT (i : Fin M) : (Tadd Q M i)ᴴ = P (Tl ((i, false) : Ltr M)) := by
  rw [Tadd_eq]
  apply P_conjT <;> simp only [Tl, sg] <;> rw [Tm_add] <;> simp [Tm_zero]

lemma Tadd_eqL (i : Fin M) : Tadd Q M i = P (Tl ((i, true) : Ltr M)) := by
  rw [Tadd_eq]; simp [Tl, sg]

/-- the letter list of one coordinate of a sequence of pairs -/
def lst {m : ℕ} (a b : Fin m → Fin M) : List (Ltr M) :=
  (List.ofFn fun ℓ => [((a ℓ, false) : Ltr M), (b ℓ, true)]).flatten

lemma lst_succ {m : ℕ} (a b : Fin (m + 1) → Fin M) :
    lst a b = (a 0, false) :: (b 0, true) :: lst (fun ℓ => a ℓ.succ) (fun ℓ => b ℓ.succ) := by
  simp [lst, List.ofFn_succ]

lemma lst_length : ∀ {m : ℕ} (a b : Fin m → Fin M), (lst a b).length = 2 * m
  | 0, a, b => by simp [lst]
  | m + 1, a, b => by
    rw [lst_succ]; simp only [List.length_cons]; rw [lst_length]; ring

lemma coord_prod : ∀ {m : ℕ} (a b : Fin m → Fin M),
    (List.ofFn fun ℓ => (Tadd Q M (a ℓ))ᴴ * Tadd Q M (b ℓ)).prod = P (Gl (lst a b))
  | 0, a, b => by simp [lst, Gl, P_one]
  | m + 1, a, b => by
    rw [List.ofFn_succ, List.prod_cons, coord_prod, lst_succ, Tadd_conjT, Tadd_eqL]
    simp only [Gl, List.map_cons, List.prod_cons]
    rw [P_mul, P_mul, Matrix.mul_assoc]

lemma card_fix_le (G : Matrix (Fin 2) (Fin 2) ℤ) :
    (Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi G y)).card ≤ Q * Q := by
  calc _ ≤ (Finset.univ : Finset (ZMod Q × ZMod Q)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Q * Q := by simp [ZMod.card]

lemma foldr_push_red : ∀ (l h : List (Ltr M)), Red h → Red (l.foldr push h)
  | [], h, hh => hh
  | x :: l, h, hh => push_red x _ (foldr_push_red l h hh)

lemma foldr_push_len : ∀ (l h : List (Ltr M)), (l.foldr push h).length ≤ h.length + l.length
  | [], h => by simp
  | x :: l, h => by
    have := push_len x (l.foldr push h)
    have := foldr_push_len l h
    simp only [List.foldr_cons, List.length_cons]; omega

/-- nonempty reduction: few fixed points -/
lemma card_fix_red (L : ℕ) (hM : 2 ≤ M) (hQ : BL M L < Q) (l : List (Ltr M)) (hl : l.length ≤ 4 * L)
    (hne : redl l ≠ []) :
    (Finset.univ.filter (fun y : ZMod Q × ZMod Q => y = phi (Gl l) y)).card ≤ Q * BL M L := by
  obtain ⟨x, t, hxt⟩ : ∃ x t, redl l = x :: t := by
    cases h : redl l with
    | nil => exact absurd h hne
    | cons x t => exact ⟨x, t, rfl⟩
  have hred : Red (x :: t) := hxt ▸ redl_red l
  have hlen : (x :: t).length ≤ 4 * L := hxt ▸ (redl_len l).trans hl
  obtain ⟨h1, h2⟩ := red_entry (by omega) x t hred
  rw [← hxt, Gl_redl] at h1 h2
  have htl : t.length ≤ 4 * L - 1 := by simp at hlen; omega
  have hM1 : (1 : ℤ) ≤ 4 * (M : ℤ) - 1 := by
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    linarith
  have hBL : ((BL M L : ℕ) : ℤ) = (4 * (M : ℤ) - 1) ^ (4 * L) + 1 := by
    unfold BL; push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hL1 : 1 ≤ 4 * L := by
    have : 1 ≤ (x :: t).length := by simp
    omega
  have hbound : |Gl l 1 0| ≤ ((BL M L : ℕ) : ℤ) := by
    rw [hBL]
    have hp : (4 * (M : ℤ) - 1) ^ t.length ≤ (4 * (M : ℤ) - 1) ^ (4 * L - 1) :=
      pow_le_pow_right₀ hM1 htl
    have hp2 : (4 * (M : ℤ) - 1) ^ (4 * L) = (4 * (M : ℤ) - 1) ^ (4 * L - 1) * (4 * (M : ℤ) - 1) := by
      rw [← pow_succ]; congr 1; omega
    have h7 : (7 : ℤ) ≤ 4 * (M : ℤ) - 1 := by
      have : (2 : ℤ) ≤ M := by exact_mod_cast hM
      linarith
    have hpos : 0 ≤ (4 * (M : ℤ) - 1) ^ (4 * L - 1) := by positivity
    nlinarith
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hmod : (((Gl l - 1) 1 0 : ℤ) : ZMod Q) ≠ 0 := by
    have e : (Gl l - 1) 1 0 = Gl l 1 0 := by simp [Matrix.sub_apply]
    rw [e]
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hlt : |Gl l 1 0| < (Q : ℤ) := by
      have : ((BL M L : ℕ) : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
      linarith
    have := Int.eq_zero_of_abs_lt_dvd h0 hlt
    exact h1 this
  have hfix := fix_card (Q := Q) (Gl l) 1 0 hmod
  have e : (Gl l - 1) 1 0 = Gl l 1 0 := by simp [Matrix.sub_apply]
  rw [e] at hfix
  refine hfix.trans (Nat.mul_le_mul_left _ ?_)
  have : ((Gl l 1 0).natAbs : ℤ) ≤ ((BL M L : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; exact hbound
  exact_mod_cast this

end coord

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

lemma Vm_prod {M N : ℕ} : ∀ (m : ℕ) (a b : Fin m → Fin M) (g h : XS M N), h.1.length + 2 * m ≤ N →
    (List.ofFn fun ℓ => Vm (N := N) (a ℓ) (b ℓ)).prod g h =
      if g.1 = (lst a b).foldr push h.1 then 1 else 0
  | 0, a, b, g, h, _ => by
    simp only [List.ofFn_zero, List.prod_nil]
    rw [Matrix.one_apply]
    have : lst a b = [] := by simp [lst]
    rw [this, List.foldr_nil]
    by_cases hgh : g = h
    · subst hgh; simp
    · rw [if_neg hgh, if_neg (fun e => hgh (Subtype.ext e))]
  | m + 1, a, b, g, h, hlen => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have hhr : Red h.1 := ((mem_RLs _).mp h.2).2
    have hlen2 := foldr_push_len (lst (fun ℓ => a ℓ.succ) (fun ℓ => b ℓ.succ)) h.1
    rw [lst_length] at hlen2
    have hFmem : (lst (fun ℓ => a ℓ.succ) (fun ℓ => b ℓ.succ)).foldr push h.1 ∈ RLs M N := by
      rw [mem_RLs]
      exact ⟨by omega, foldr_push_red _ _ hhr⟩
    rw [Finset.sum_eq_single ⟨_, hFmem⟩]
    · rw [Vm_prod m (fun ℓ => a ℓ.succ) (fun ℓ => b ℓ.succ) ⟨_, hFmem⟩ h (by omega)]
      simp only [Vm, if_true, mul_one]
      rw [lst_succ]
      rfl
    · intro y _ hy
      rw [Vm_prod m (fun ℓ => a ℓ.succ) (fun ℓ => b ℓ.succ) y h (by omega)]
      rw [if_neg (fun h' => hy (Subtype.ext h')), mul_zero]
    · simp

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

namespace L6

open L5

section final

variable {M r : ℕ}

lemma trace_expand (Q : ℕ) [NeZero Q] (m : ℕ) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ)
    (hW : ∀ I, W I I = 0) :
    ((opA (Uadd Q M r) W) ^ m).trace = ∑ s : Fin m → KK M r, (∏ ℓ, W (s ℓ).1 (s ℓ).2) *
      ∏ ν, (P (Q := Q) (Gl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν)))).trace := by
  have hA : opA (Uadd Q M r) W = ∑ p : KK M r,
      W p.1 p.2 • tens (fun ν => (Tadd Q M (p.1 ν))ᴴ * Tadd Q M (p.2 ν)) := by
    unfold opA
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro I _; apply Finset.sum_congr rfl; intro J _
    split_ifs with h
    · subst h; rw [hW, zero_smul]
    · congr 1
      show (tens (fun ν => Tadd Q M (I ν)))ᴴ * tens (fun ν => Tadd Q M (J ν)) = _
      rw [tens_conjTranspose, tens_mul]
  rw [hA, sum_pow_expand, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [listprod_smul, tens_listprod, Matrix.trace_smul, tens_trace, smul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl; intro ν _
  rw [coord_prod]

lemma nil_mem (M N : ℕ) : ([] : List (Ltr M)) ∈ RLs M N := by
  rw [mem_RLs]; exact ⟨by simp, trivial⟩

def eV (M N r : ℕ) : Fin r → XS M N := fun _ => ⟨[], nil_mem M N⟩

lemma S_expand (L : ℕ) (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) :
    ((Bfull (N := 4 * L) W) ^ (2 * L)) (eV M (4 * L) r) (eV M (4 * L) r) =
      ∑ s : Fin (2 * L) → KK M r, (∏ ℓ, W (s ℓ).1 (s ℓ).2) *
        ∏ ν, (if ([] : List (Ltr M)) = redl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν))
          then (1 : ℂ) else 0) := by
  rw [Bfull, sum_pow_expand, Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro s _
  rw [listprod_smul, tens_listprod, Matrix.smul_apply, smul_eq_mul]
  congr 1
  simp only [tens]
  apply Finset.prod_congr rfl; intro ν _
  rw [Vm_prod (2 * L) _ _ _ _ (by simp [eV]; omega)]
  rfl

lemma pow_norm {X : Type*} [Fintype X] [DecidableEq X] (B : Matrix X X ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ v, nrm (B *ᵥ v) ≤ c * nrm v) : ∀ (m : ℕ) (v : X → ℂ), nrm ((B ^ m) *ᵥ v) ≤ c ^ m * nrm v := by
  intro m
  induction m with
  | zero => intro v; simp
  | succ m ih =>
    intro v
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc nrm (B *ᵥ (B ^ m *ᵥ v)) ≤ c * nrm (B ^ m *ᵥ v) := hB _
      _ ≤ c * (c ^ m * nrm v) := mul_le_mul_of_nonneg_left (ih v) hc
      _ = c ^ (m + 1) * nrm v := by ring

lemma entry_le_nrm {X : Type*} [Fintype X] (f : X → ℂ) (x : X) : ‖f x‖ ≤ nrm f := by
  have h1 : ‖f x‖ ^ 2 ≤ nrm f ^ 2 := by
    rw [nrm_sq]
    exact Finset.single_le_sum (f := fun y => ‖f y‖ ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
  exact le_of_pow_le_pow_left₀ (by norm_num) (nrm_nonneg f) h1

lemma nrm_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) : nrm (Pi.single x (1 : ℂ)) = 1 := by
  have h : nrm (Pi.single x (1 : ℂ)) ^ 2 = 1 := by
    rw [nrm_sq]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_apply, hy]
    · simp
  have h0 := nrm_nonneg (Pi.single x (1 : ℂ))
  nlinarith [h]

lemma prod_le_of_one {r : ℕ} (f : Fin r → ℝ) (h0 : ∀ ν, 0 ≤ f ν) (h1 : ∀ ν, f ν ≤ 1) (ν0 : Fin r) (x : ℝ)
    (hx : f ν0 ≤ x) : ∏ ν, f ν ≤ x := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ν0)]
  have hp : ∏ ν ∈ Finset.univ.erase ν0, f ν ≤ 1 :=
    Finset.prod_le_one (fun ν _ => h0 ν) (fun ν _ => h1 ν)
  have hp0 : 0 ≤ ∏ ν ∈ Finset.univ.erase ν0, f ν := Finset.prod_nonneg (fun ν _ => h0 ν)
  nlinarith [h0 ν0]

end final

end L6

open L6 L5 in
/-- Lemma 6, arXiv:2609.26743v2, Supplement p. 9 (PDF 14).
Let `M ≥ 2`, `Q = 2^q`, `r ≥ 1`, `L ≥ 1` and `Q > B_L`. Set `k = M^r`, `n = Q^{2r}`,
`Δ_r = √((M+9)^r − M^r)`, and `U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`, `I ∈ [M]^r`. For every zero-diagonal
Hermitian `W ∈ M_k(ℂ)`, `Tr A(W)^{2L} / n ≤ (Δ_r^{2L} + (B_L/Q) [k(k−1)]^L) ‖W‖₂^{2L}` (58). -/
theorem solution (M q r L : ℕ) (hM : 2 ≤ M) (hr : 1 ≤ r) (hL : 1 ≤ L) (hQ : BL M L < 2 ^ q)
    (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (hW : IsZeroDiagHerm W) :
    ((opA (Uadd (2 ^ q) M r) W) ^ (2 * L)).trace.re / ((2 : ℝ) ^ q) ^ (2 * r) ≤
      (DeltaR M r ^ (2 * L) +
          (BL M L : ℝ) / (2 : ℝ) ^ q * ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1)) ^ L) *
        hsNorm W ^ (2 * L) := by
  classical
  have hW0 : ∀ I, W I I = 0 := hW.2
  have hQpos : 0 < 2 ^ q := by positivity
  haveI : NeZero (2 ^ q) := ⟨hQpos.ne'⟩
  set Q : ℕ := 2 ^ q with hQdef
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  set m := 2 * L with hm
  -- coordinate fixed-point counts
  set c : (Fin m → KK M r) → Fin r → ℕ := fun s ν =>
    (Finset.univ.filter (fun y : ZMod Q × ZMod Q =>
      y = phi (Gl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν))) y)).card with hc
  set w : (Fin m → KK M r) → ℂ := fun s => ∏ ℓ, W (s ℓ).1 (s ℓ).2 with hw
  set ind : (Fin m → KK M r) → ℂ := fun s => ∏ ν, (if ([] : List (Ltr M)) =
      redl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν)) then (1 : ℂ) else 0) with hind
  -- trace expansion
  have htr : ((opA (Uadd Q M r) W) ^ m).trace = ∑ s, w s * ((∏ ν, c s ν : ℕ) : ℂ) := by
    rw [trace_expand Q m W hW0]
    apply Finset.sum_congr rfl; intro s _
    rw [Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl; intro ν _
    exact trace_P _
  have hn : ((2 : ℝ) ^ q) ^ (2 * r) = ((Q : ℝ) ^ 2) ^ r := by
    rw [hQdef]; push_cast; rw [← pow_mul, ← pow_mul]; ring_nf
  -- per-sequence bound
  have hBLQ : ((BL M L : ℕ) : ℝ) < Q := by exact_mod_cast hQ
  have hterm : ∀ s, (w s).re * ((∏ ν, c s ν : ℕ) : ℝ) / ((Q : ℝ) ^ 2) ^ r ≤
      (w s * ind s).re + (BL M L : ℝ) / Q * ‖w s‖ := by
    intro s
    have hτ : ((∏ ν, c s ν : ℕ) : ℝ) / ((Q : ℝ) ^ 2) ^ r = ∏ ν, ((c s ν : ℝ) / (Q : ℝ) ^ 2) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle1 : ∀ ν, (c s ν : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
      intro ν
      rw [div_le_one (by positivity)]
      have := card_fix_le (Q := Q) (Gl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν)))
      have h' : (c s ν : ℝ) ≤ (Q : ℝ) * Q := by exact_mod_cast this
      nlinarith
    have hge0 : ∀ ν, 0 ≤ (c s ν : ℝ) / (Q : ℝ) ^ 2 := fun ν => by positivity
    rw [mul_div_assoc, hτ]
    by_cases hall : ∀ ν, ([] : List (Ltr M)) = redl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν))
    · have hind1 : ind s = 1 := by
        simp only [hind]; apply Finset.prod_eq_one; intro ν _; rw [if_pos (hall ν)]
      have hτ1 : ∀ ν, (c s ν : ℝ) / (Q : ℝ) ^ 2 = 1 := by
        intro ν
        have hG : Gl (lst (fun ℓ => (s ℓ).1 ν) (fun ℓ => (s ℓ).2 ν)) = 1 := by
          rw [← Gl_redl, ← hall ν]; simp [Gl]
        have hcard : c s ν = Q * Q := by
          simp only [hc, hG, phi_one]
          simp [ZMod.card]
        rw [hcard]; push_cast; field_simp
      rw [hind1, mul_one, Finset.prod_congr rfl (fun ν _ => hτ1 ν), Finset.prod_const_one, mul_one]
      have : 0 ≤ (BL M L : ℝ) / Q * ‖w s‖ := by positivity
      linarith
    · push_neg at hall
      obtain ⟨ν0, hν0⟩ := hall
      have hind0 : ind s = 0 := by
        simp only [hind]; apply Finset.prod_eq_zero (Finset.mem_univ ν0); rw [if_neg hν0]
      have hlen : (lst (fun ℓ => (s ℓ).1 ν0) (fun ℓ => (s ℓ).2 ν0)).length ≤ 4 * L := by
        rw [lst_length]; omega
      have hcr := card_fix_red (Q := Q) L hM hQ _ hlen (fun h => hν0 h.symm)
      have hf0 : (c s ν0 : ℝ) / (Q : ℝ) ^ 2 ≤ (BL M L : ℝ) / Q := by
        rw [div_le_div_iff₀ (by positivity) hQR]
        have h' : (c s ν0 : ℝ) ≤ (Q : ℝ) * (BL M L : ℝ) := by exact_mod_cast hcr
        nlinarith
      have hprod := prod_le_of_one _ hge0 hle1 ν0 _ hf0
      have hprod0 : 0 ≤ ∏ ν, ((c s ν : ℝ) / (Q : ℝ) ^ 2) := Finset.prod_nonneg (fun ν _ => hge0 ν)
      rw [hind0, mul_zero, Complex.zero_re, zero_add]
      have hre : (w s).re ≤ ‖w s‖ := Complex.re_le_norm _
      have hnorm0 : 0 ≤ ‖w s‖ := norm_nonneg _
      calc (w s).re * ∏ ν, ((c s ν : ℝ) / (Q : ℝ) ^ 2) ≤ ‖w s‖ * ∏ ν, ((c s ν : ℝ) / (Q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hre hprod0
        _ ≤ ‖w s‖ * ((BL M L : ℝ) / Q) := mul_le_mul_of_nonneg_left hprod hnorm0
        _ = (BL M L : ℝ) / Q * ‖w s‖ := by ring
  -- the main sum
  have hsum1 : ((opA (Uadd Q M r) W) ^ m).trace.re / ((2 : ℝ) ^ q) ^ (2 * r) ≤
      (∑ s, w s * ind s).re + (BL M L : ℝ) / Q * ∑ s, ‖w s‖ := by
    rw [htr, hn, Complex.re_sum, Finset.sum_div, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    have e : (w s * ((∏ ν, c s ν : ℕ) : ℂ)).re = (w s).re * ((∏ ν, c s ν : ℕ) : ℝ) := by
      rw [show ((∏ ν, c s ν : ℕ) : ℂ) = (((∏ ν, c s ν : ℕ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_mul_ofReal]
    rw [e]
    exact hterm s
  -- the free part
  have hz0 : 0 < M := by omega
  set z0 : Fin M := ⟨0, hz0⟩
  set hs := hsNorm W with hhs
  have hhs2 : Real.sqrt (∑ p : KK M r, ‖W p.1 p.2‖ ^ 2) = hs := by
    rw [hhs, hsNorm, Fintype.sum_prod_type]
  have hS : ‖∑ s, w s * ind s‖ ≤ (DeltaR M r * hs) ^ m := by
    have e1 := S_expand (M := M) (r := r) L W
    rw [← hm] at e1
    have hB := Bfull_norm (N := 4 * L) z0 W hW0
    rw [hhs2] at hB
    have hc0 : 0 ≤ DeltaR M r * hs := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hpow := pow_norm (Bfull (N := 4 * L) W) (DeltaR M r * hs) hc0 hB m
      (Pi.single (eV M (4 * L) r) (1 : ℂ))
    rw [nrm_single, mul_one] at hpow
    have hent := entry_le_nrm ((Bfull (N := 4 * L) W ^ m) *ᵥ Pi.single (eV M (4 * L) r) (1 : ℂ))
      (eV M (4 * L) r)
    have hev : ((Bfull (N := 4 * L) W ^ m) *ᵥ Pi.single (eV M (4 * L) r) (1 : ℂ)) (eV M (4 * L) r) =
        ((Bfull (N := 4 * L) W) ^ m) (eV M (4 * L) r) (eV M (4 * L) r) := by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp
    rw [hev] at hent
    have : (∑ s, w s * ind s) = ((Bfull (N := 4 * L) W) ^ m) (eV M (4 * L) r) (eV M (4 * L) r) := by
      rw [e1]
    rw [this]
    exact hent.trans hpow
  -- the counting part
  have hk : (Fintype.card (Fin r → Fin M) : ℝ) = (M : ℝ) ^ r := by simp
  have hL1 : ∑ s, ‖w s‖ = (∑ p : KK M r, ‖W p.1 p.2‖) ^ m := by
    have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (KK M r)))
      (fun _ p => ‖W p.1 p.2‖)
    simp only [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    apply Finset.sum_congr rfl; intro s _
    simp only [hw, norm_prod]
  have hCS : (∑ p : KK M r, ‖W p.1 p.2‖) ^ 2 ≤
      ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1)) * ∑ p : KK M r, ‖W p.1 p.2‖ ^ 2 := by
    have hsub : ∑ p : KK M r, ‖W p.1 p.2‖ =
        ∑ p ∈ (Finset.univ : Finset (Fin r → Fin M)).offDiag, ‖W p.1 p.2‖ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at hp
      rw [hp, hW0]; simp
    rw [hsub]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    have hcard : (((Finset.univ : Finset (Fin r → Fin M)).offDiag.card : ℕ) : ℝ) =
        (M : ℝ) ^ r * ((M : ℝ) ^ r - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ]
      have h1 : Fintype.card (Fin r → Fin M) ≤ Fintype.card (Fin r → Fin M) * Fintype.card (Fin r → Fin M) :=
        Nat.le_mul_self _
      rw [Nat.cast_sub h1]; push_cast; rw [hk]; ring
    rw [hcard]
    apply mul_le_mul_of_nonneg_left
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    · have : (1 : ℝ) ≤ (M : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
      nlinarith
  have hcount : ∑ s, ‖w s‖ ≤ ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1)) ^ L * hs ^ (2 * L) := by
    rw [hL1, hm, pow_mul, pow_mul]
    have hs2 : hs ^ 2 = ∑ p : KK M r, ‖W p.1 p.2‖ ^ 2 := by
      rw [← hhs2, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
    rw [hs2, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hCS L
  -- assemble
  calc _ ≤ (∑ s, w s * ind s).re + (BL M L : ℝ) / Q * ∑ s, ‖w s‖ := hsum1
    _ ≤ (DeltaR M r * hs) ^ m + (BL M L : ℝ) / Q * (((M : ℝ) ^ r * ((M : ℝ) ^ r - 1)) ^ L * hs ^ (2 * L)) := by
      apply add_le_add
      · exact (Complex.re_le_norm _).trans hS
      · exact mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by
      rw [hm, mul_pow, hQdef]; push_cast; ring
