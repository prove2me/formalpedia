-- Prove2me | solution 1 for QMACollapse.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:52:23.813495+00:00
-- url     : https://prove2.me/submissions/93837bc0-36f9-4cb7-9f79-0390161cd2db

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

open QMACollapse
namespace E6Aux

lemma foldl_xor_acc {α : Type*} (l : List α) (f : α → Bool) (acc : Bool) :
    l.foldl (fun acc i => xor acc (f i)) acc =
      xor acc (l.foldl (fun acc i => xor acc (f i)) false) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih (xor acc (f x)), ih (xor false (f x))]
    cases acc <;> cases f x <;> simp

lemma foldl_xor_add {α : Type*} (l : List α) (f g : α → Bool) :
    l.foldl (fun acc i => xor acc (xor (f i) (g i))) false =
      xor (l.foldl (fun acc i => xor acc (f i)) false)
        (l.foldl (fun acc i => xor acc (g i)) false) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [foldl_xor_acc l _ (xor false (xor (f x) (g x))), foldl_xor_acc l f (xor false (f x)),
      foldl_xor_acc l g (xor false (g x)), ih]
    cases f x <;> cases g x <;>
      cases (l.foldl (fun acc i => xor acc (f i)) false) <;>
      cases (l.foldl (fun acc i => xor acc (g i)) false) <;> simp

lemma foldl_xor_single {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (f : α → Bool)
    (j : α) (hf : ∀ i, i ≠ j → f i = false) :
    l.foldl (fun acc i => xor acc (f i)) false = if j ∈ l then f j else false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    rw [foldl_xor_acc, ih hl.2]
    by_cases hx : x = j
    · subst hx
      simp [hl.1]
    · have hfx := hf x hx
      have hj : j ∈ x :: l ↔ j ∈ l := by
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h.symm hx
          · exact h
        · exact Or.inr
      rw [hfx]
      by_cases hjl : j ∈ l
      · simp [hjl]
      · simp [hjl, hj]

/-- The unit vector `e_j`. -/
def unitB {n : ℕ} (j : Fin n) : Basis n := fun i => decide (i = j)

lemma dotF2_bxor {n : ℕ} (a b c : Basis n) :
    dotF2 a (bxor b c) = xor (dotF2 a b) (dotF2 a c) := by
  unfold dotF2 bxor
  rw [← foldl_xor_add]
  congr 1
  funext acc i
  cases a i <;> cases b i <;> cases c i <;> simp

lemma dotF2_unit {n : ℕ} (a : Basis n) (j : Fin n) : dotF2 a (unitB j) = a j := by
  unfold dotF2 unitB
  rw [foldl_xor_single (List.finRange n) (List.nodup_finRange n) _ j (fun i hi => by simp [hi])]
  simp

lemma bxor_bxor_cancel {n : ℕ} (w e : Basis n) : bxor (bxor w e) e = w := by
  funext i; unfold bxor; cases w i <;> cases e i <;> simp

lemma card_half {n : ℕ} (d : Basis n) (hd : d ≠ zeroBasis n) (a : Basis n) (b : Bool) :
    ((Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = b)).card : ℝ) =
      (2 : ℝ) ^ n / 2 := by
  obtain ⟨j, hj⟩ : ∃ j, d j = true := by
    by_contra h
    push Not at h
    exact hd (funext fun i => by simpa [zeroBasis] using h i)
  have hflip : ∀ w, dotF2 d (bxor a (bxor w (unitB j))) = !dotF2 d (bxor a w) := by
    intro w
    have : bxor a (bxor w (unitB j)) = bxor (bxor a w) (unitB j) := by
      funext i; unfold bxor; cases a i <;> cases w i <;> cases unitB j i <;> simp
    rw [this, dotF2_bxor, dotF2_unit, hj]
    cases dotF2 d (bxor a w) <;> simp
  have hcard : (Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = b)).card =
      (Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = !b)).card := by
    apply Finset.card_nbij' (fun w => bxor w (unitB j)) (fun w => bxor w (unitB j))
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      rw [hflip, hw]
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      rw [hflip, hw]; simp
    · intro w _; exact bxor_bxor_cancel w _
    · intro w _; exact bxor_bxor_cancel w _
  have htot : (Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = b)).card +
      (Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = !b)).card = 2 ^ n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Basis n))) (fun w : Basis n => dotF2 d (bxor a w) = b)
    have hneg : (Finset.univ.filter (fun w : Basis n => ¬ dotF2 d (bxor a w) = b)) =
        (Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = !b)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases dotF2 d (bxor a w) <;> cases b <;> simp
    rw [hneg] at this
    rw [this, Finset.card_univ]
    simp [Fintype.card_fun, Fintype.card_bool]
  have h2 : ((Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = b)).card : ℝ) * 2 =
      (2 : ℝ) ^ n := by
    have : ((Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = b)).card : ℝ) +
        ((Finset.univ.filter (fun w : Basis n => dotF2 d (bxor a w) = !b)).card : ℝ) =
        (2 : ℝ) ^ n := by exact_mod_cast htot
    rw [← hcard] at this
    linarith
  field_simp
  linarith

end E6Aux

open E6Aux in
/-- **Eq. (6)** (proof of Lemma 3.2, p. 13). For fixed `t` and `d` and all other client randomness
fixed, averaging over the hidden strings `{x_{i,1−t_i}}_i`:
`E 1[Valid_X(d)] = (1/T) · 1[∀ i ∈ [log T], d⁽¹⁾_i ≠ 0]`, `T = 2^τ`. -/
theorem solution (lam τ n : ℕ) (X : ClawRand lam τ n) (t : Basis τ) (d : Basis (τ * blockLen lam n)) :
    avg (fun z : Fin τ → Basis n => if ClawValid (replaceHidden X t z) d then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ τ)⁻¹ * (if NonzeroChecks (lam := lam) d then 1 else 0) := by
  classical
  -- the per-block condition
  set a : Fin τ → Basis n := fun i => X.2.1 i (t i) with ha
  set b : Fin τ → Bool := fun i => xor (dParts d i).1
    (dotF2 (dParts d i).2.2 (bxor (X.2.2 i false) (X.2.2 i true))) with hb
  have hvalid : ∀ z : Fin τ → Basis n, ClawValid (replaceHidden X t z) d ↔
      ∀ i, (dParts d i).2.1 ≠ zeroBasis n ∧ dotF2 (dParts d i).2.1 (bxor (a i) (z i)) = b i := by
    intro z
    unfold ClawValid replaceHidden
    apply forall_congr'
    intro i
    apply and_congr Iff.rfl
    have hx : bxor (if false = t i then X.2.1 i false else z i)
        (if true = t i then X.2.1 i true else z i) = bxor (a i) (z i) := by
      simp only [ha]
      cases hti : t i
      · simp
      · simp only [Bool.false_eq_true, if_false, if_true]
        funext k; unfold bxor; cases z i k <;> cases X.2.1 i true k <;> simp
    simp only [hx, hb]
    cases (dParts d i).1 <;> cases dotF2 (dParts d i).2.1 (bxor (a i) (z i)) <;>
      cases dotF2 (dParts d i).2.2 (bxor (X.2.2 i false) (X.2.2 i true)) <;> simp
  have hind : ∀ z : Fin τ → Basis n,
      (if ClawValid (replaceHidden X t z) d then (1 : ℝ) else 0) =
        ∏ i, (if (dParts d i).2.1 ≠ zeroBasis n ∧
          dotF2 (dParts d i).2.1 (bxor (a i) (z i)) = b i then (1 : ℝ) else 0) := by
    intro z
    rw [Fintype.prod_boole]
    by_cases h : ClawValid (replaceHidden X t z) d
    · rw [if_pos h, if_pos ((hvalid z).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hvalid z).mpr h'))]
  have hfac : ∀ i, (∑ w : Basis n, (if (dParts d i).2.1 ≠ zeroBasis n ∧
      dotF2 (dParts d i).2.1 (bxor (a i) w) = b i then (1 : ℝ) else 0)) =
      if (dParts d i).2.1 ≠ zeroBasis n then (2 : ℝ) ^ n / 2 else 0 := by
    intro i
    rw [Finset.sum_boole]
    by_cases h0 : (dParts d i).2.1 ≠ zeroBasis n
    · rw [if_pos h0]
      have hf : (Finset.univ.filter (fun w : Basis n => (dParts d i).2.1 ≠ zeroBasis n ∧
          dotF2 (dParts d i).2.1 (bxor (a i) w) = b i)) =
          Finset.univ.filter (fun w : Basis n => dotF2 (dParts d i).2.1 (bxor (a i) w) = b i) := by
        apply Finset.filter_congr; intro w _; exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
      rw [hf]; exact card_half _ h0 _ _
    · rw [if_neg h0]
      have hf : (Finset.univ.filter (fun w : Basis n => (dParts d i).2.1 ≠ zeroBasis n ∧
          dotF2 (dParts d i).2.1 (bxor (a i) w) = b i)) = ∅ := by
        apply Finset.filter_false_of_mem; intro w _ h; exact h0 h.1
      rw [hf]; simp
  unfold avg
  simp only [hind]
  rw [← Fintype.prod_sum (fun (i : Fin τ) (w : Basis n) =>
    if (dParts d i).2.1 ≠ zeroBasis n ∧ dotF2 (dParts d i).2.1 (bxor (a i) w) = b i
    then (1 : ℝ) else 0)]
  simp only [hfac]
  rw [Fintype.prod_ite_zero]
  have hcard : (Fintype.card (Fin τ → Basis n) : ℝ) = ((2 : ℝ) ^ n) ^ τ := by
    simp [Fintype.card_fun, Fintype.card_bool]
  rw [hcard]
  by_cases h : ∀ i, (dParts d i).2.1 ≠ zeroBasis n
  · have hN : NonzeroChecks (lam := lam) d := h
    rw [if_pos h, if_pos hN, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow,
      ← pow_mul]
    have h2 : (2 : ℝ) ^ (n * τ) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ τ ≠ 0 := by positivity
    field_simp
  · have hN : ¬ NonzeroChecks (lam := lam) d := h
    rw [if_neg h, if_neg hN]; simp
