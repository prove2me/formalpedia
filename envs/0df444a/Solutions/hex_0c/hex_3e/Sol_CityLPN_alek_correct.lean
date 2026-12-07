-- Prove2me | solution 1 for CityLPN.alek_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:39:22.000508+00:00
-- url     : https://prove2.me/submissions/befe26e8-453c-4dd5-b932-281be8c666ef

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPNAux
open CityLPN

theorem prob_def {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_def, Finset.sum_boole]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_def]; positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_def]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω)

theorem prob_or_le {Ω : Type*} [Fintype Ω] {E F G : Ω → Prop} (h : ∀ ω, E ω → F ω ∨ G ω) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_def, prob_def, prob_def, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter F ∪ Finset.univ.filter G).card :=
    Finset.card_le_card (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      exact h ω hω)
  exact_mod_cast h1.trans (Finset.card_union_le _ _)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {E : Ω → Prop}
    {E' : Ω' → Prop} (h : ∀ ω, E ω ↔ E' (e ω)) : prob E = prob E' :=
  (prob_congr h).trans (prob_equiv e E')

theorem prob_and_indep {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun w : α × β => E w.1 ∧ F w.2) = prob E * prob F := by
  classical
  rw [prob_def, prob_def, prob_def]
  have : (Finset.univ.filter fun w : α × β => E w.1 ∧ F w.2) =
      (Finset.univ.filter E) ×ˢ (Finset.univ.filter F) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_def]
  simp

theorem prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  have := prob_and_indep E (fun _ : β => True)
  rw [prob_true, mul_one] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (F : β → Prop) :
    prob (fun w : α × β => F w.2) = prob F := by
  have := prob_and_indep (fun _ : α => True) F
  rw [prob_true, one_mul] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd_le {α β : Type*} [Fintype α] [Fintype β] (F : β → Prop) :
    prob (fun w : α × β => F w.2) ≤ prob F := by
  have := prob_and_indep (fun _ : α => True) F
  have h2 : prob (fun w : α × β => F w.2) = prob (fun _ : α => True) * prob F := by
    rw [← this]; exact prob_congr (by simp)
  rw [h2]
  exact mul_le_of_le_one_left (prob_nonneg _) (prob_le_one _)

/-- If every slice has probability at most `p`, so does the whole event. -/
theorem prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (p : ℝ)
    (hp : 0 ≤ p) (h : ∀ a, prob (fun b => E (a, b)) ≤ p) : prob E ≤ p := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hβ | hβ
  · simp [hβ, hp]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · simp [hα, hp]
  have hβ' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  rw [div_le_iff₀ (by positivity)]
  have h' : ∀ a, (∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ p * Fintype.card β := by
    intro a
    have := h a
    rw [prob_eq_sum, div_le_iff₀ hβ'] at this
    exact this
  calc (∑ a, ∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ ∑ _a : α, p * Fintype.card β :=
        Finset.sum_le_sum (fun a _ => h' a)
    _ = p * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Characters of `ZMod 2` -/

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_ne_zero (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem zmod2_neg (x : ZMod 2) : -x = x := by revert x; decide

theorem zmod2_sub (x y : ZMod 2) : x - y = x + y := by revert x y; decide

noncomputable def chi (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h2 : ((1 : ZMod 2) + 1 = 1) = False := by simp
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi, h2]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem ind_eq_chi (x : ZMod 2) : (if x = 1 then (1 : ℝ) else 0) = (1 - chi x) / 2 := by
  unfold chi; split_ifs <;> norm_num

/-- The bias `E[(-1)^X]` of a bit. -/
noncomputable def bias {Ω : Type*} [Fintype Ω] (X : Ω → ZMod 2) : ℝ :=
  (∑ ω, chi (X ω)) / (Fintype.card Ω : ℝ)

theorem prob_eq_bias {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    prob (fun ω => X ω = 1) = (1 - bias X) / 2 := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_sum, bias]
  simp_rw [ind_eq_chi]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem bias_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    bias X = 1 - 2 * prob (fun ω => X ω = 1) := by
  rw [prob_eq_bias]; ring

theorem bias_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → ZMod 2) :
    bias (fun ω : ∀ i, Ω i => ∑ i, X i (ω i)) = ∏ i, bias (X i) := by
  unfold bias
  have hχ : ∀ ω : ∀ i, Ω i, chi (∑ i, X i (ω i)) = ∏ i, chi (X i (ω i)) :=
    fun ω => chi_sum _ _
  simp_rw [hχ]
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem bias_prod_add {α β : Type*} [Fintype α] [Fintype β] (X : α → ZMod 2) (Y : β → ZMod 2) :
    bias (fun w : α × β => X w.1 + Y w.2) = bias X * bias Y := by
  unfold bias
  simp_rw [chi_add]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm,
    Finset.sum_mul_sum]

theorem bias_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (X : Ω' → ZMod 2) :
    bias (fun ω => X (e ω)) = bias X := by
  unfold bias
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun ω' => chi (X ω'))]

theorem bias_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {X : Ω → ZMod 2}
    {X' : Ω' → ZMod 2} (h : ∀ ω, X ω = X' (e ω)) : bias X = bias X' := by
  have : X = fun ω => X' (e ω) := funext h
  rw [this, bias_equiv]

theorem bias_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (Y : β → ZMod 2) :
    bias (fun w : α × β => Y w.2) = bias Y := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bias
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

/-! ### Noise -/

theorem bias_bit (N : Noise) : bias N.bit = 1 - 2 * N.rate := by
  rw [bias_eq]; rfl

theorem bias_bit_mul (N : Noise) :
    bias (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2) = 1 - 2 * N.rate ^ 2 := by
  rw [bias_eq]
  have : prob (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2 = 1) = N.rate * N.rate := by
    unfold Noise.rate
    rw [← prob_and_indep]
    apply prob_congr
    intro c
    generalize N.bit c.1 = x
    generalize N.bit c.2 = y
    revert x y; decide
  rw [this]; ring

end CityLPNAux

namespace CityLPNAux
open CityLPN Matrix

/-- Regroup key and encryption coins into independent pairs. -/
def corrEquiv (M C : Type) (I J : Type) :
    ((M × (J → C) × (I → C)) × ((I → C) × (J → C) × C)) ≃
      (M × (((I → C × C) × (J → C × C)) × C)) where
  toFun w := (w.1.1, ((fun i => (w.2.1 i, w.1.2.2 i), fun j => (w.2.2.1 j, w.1.2.1 j)), w.2.2.2))
  invFun p := ((p.1, fun j => (p.2.1.2 j).2, fun i => (p.2.1.1 i).2),
    (fun i => (p.2.1.1 i).1, fun j => (p.2.1.2 j).1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem dec_eq (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (μ : ZMod 2) (A : Matrix I J (ZMod 2)) (cs : J → N.NC) (ce : I → N.NC) (cr : I → N.NC)
    (c1 : J → N.NC) (c2 : N.NC) :
    alekDec (alekSK N (A, cs, ce)) (alekEnc N (alekPK N (A, cs, ce)) μ (cr, c1, c2)) =
      μ + ((∑ i, N.bit (cr i) * N.bit (ce i) + ∑ j, N.bit (c1 j) * N.bit (cs j)) + N.bit c2) := by
  simp only [alekDec, alekSK, alekEnc, alekPK, dotProduct_add, add_dotProduct,
    Matrix.dotProduct_mulVec, zmod2_sub]
  have h := zmod2_add_self (N.vec cr ᵥ* A ⬝ᵥ N.vec cs)
  simp only [dotProduct, Noise.vec] at h ⊢
  linear_combination h

end CityLPNAux

open CityLPN CityLPNAux in
theorem solution (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (μ : ZMod 2) :
    prob (fun w : KC N I J × EC N I J =>
        alekDec (alekSK N w.1) (alekEnc N (alekPK N w.1) μ w.2) ≠ μ) =
      (1 - (1 - 2 * N.rate ^ 2) ^ (Fintype.card I + Fintype.card J) * (1 - 2 * N.rate)) / 2 := by
  have hev : prob (fun w : KC N I J × EC N I J =>
        alekDec (alekSK N w.1) (alekEnc N (alekPK N w.1) μ w.2) ≠ μ) =
      prob (fun w : KC N I J × EC N I J =>
        ((∑ i, N.bit (w.2.1 i) * N.bit (w.1.2.2 i) + ∑ j, N.bit (w.2.2.1 j) * N.bit (w.1.2.1 j))
          + N.bit w.2.2.2) = 1) := by
    apply prob_congr
    rintro ⟨⟨A, cs, ce⟩, ⟨cr, c1, c2⟩⟩
    rw [dec_eq]
    generalize ((∑ i, N.bit (cr i) * N.bit (ce i) + ∑ j, N.bit (c1 j) * N.bit (cs j))
      + N.bit c2) = x
    revert μ x; decide
  rw [hev, prob_eq_bias]
  have h0 := bias_of_equiv (corrEquiv (Matrix I J (ZMod 2)) N.NC I J)
    (X := fun w : KC N I J × EC N I J =>
        ((∑ i, N.bit (w.2.1 i) * N.bit (w.1.2.2 i) + ∑ j, N.bit (w.2.2.1 j) * N.bit (w.1.2.1 j))
          + N.bit w.2.2.2))
    (X' := fun p : Matrix I J (ZMod 2) × (((I → N.NC × N.NC) × (J → N.NC × N.NC)) × N.NC) =>
        ((∑ i, N.bit (p.2.1.1 i).1 * N.bit (p.2.1.1 i).2 +
          ∑ j, N.bit (p.2.1.2 j).1 * N.bit (p.2.1.2 j).2) + N.bit p.2.2))
    (fun w => rfl)
  have h1 := bias_snd (α := Matrix I J (ZMod 2))
    (fun q : ((I → N.NC × N.NC) × (J → N.NC × N.NC)) × N.NC =>
      (∑ i, N.bit (q.1.1 i).1 * N.bit (q.1.1 i).2 + ∑ j, N.bit (q.1.2 j).1 * N.bit (q.1.2 j).2)
        + N.bit q.2)
  have h2 := bias_prod_add
    (fun q : (I → N.NC × N.NC) × (J → N.NC × N.NC) =>
      ∑ i, N.bit (q.1 i).1 * N.bit (q.1 i).2 + ∑ j, N.bit (q.2 j).1 * N.bit (q.2 j).2) N.bit
  have h3 := bias_prod_add
    (fun f : I → N.NC × N.NC => ∑ i, N.bit (f i).1 * N.bit (f i).2)
    (fun g : J → N.NC × N.NC => ∑ j, N.bit (g j).1 * N.bit (g j).2)
  have h4 := bias_pi (fun _ : I => N.NC × N.NC) (fun _ c => N.bit c.1 * N.bit c.2)
  have h5 := bias_pi (fun _ : J => N.NC × N.NC) (fun _ c => N.bit c.1 * N.bit c.2)
  rw [h0, h1, h2, h3, h4, h5, bias_bit_mul, bias_bit]
  simp only [Finset.prod_const, Finset.card_univ, pow_add]
