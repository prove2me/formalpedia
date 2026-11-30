-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.fact_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:02:29.929314+00:00
-- url     : https://prove2.me/submissions/71ae0f50-a1e1-482e-ac93-fb608b5d530e

import Definitions.hex_2a.hex_28.Def_ExactLearningSeparation678_Randomized_Construction
import Theorems.hex_12.hex_d8.Thm_ExactLearningSeparation678_Randomized_fact_3_3

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.Fact34

lemma card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

lemma zmod2_eq (x y : ZMod 2) (h : (x = 1 ↔ y = 1)) : x = y := by
  revert x y; decide

lemma dot_basis (m : Size) (i : Fin (6 * m.val)) (v : F m) :
    dot m (binaryBasis m i) v = decide ((binaryBasis m).repr v i = 1) := by
  unfold dot
  congr 1
  rw [Module.Basis.repr_self]
  simp [Finsupp.single_apply]

lemma eq_of_dot (m : Size) (v w : F m) (h : ∀ b, dot m b v = dot m b w) : v = w := by
  apply (binaryBasis m).repr.injective
  ext i
  have := h (binaryBasis m i)
  rw [dot_basis, dot_basis] at this
  apply zmod2_eq
  simpa using this

lemma inj (m : Size) : Function.Injective (concept m) := by
  rintro ⟨a, s⟩ ⟨a', s'⟩ h
  have hblk : ∀ x c z, decide (z = pTrunc m a (c + x * s)) = decide (z = pTrunc m a' (c + x * s')) :=
    fun x c z => congrFun h (Sum.inl (x, c, z))
  have hP : pTrunc m a = pTrunc m a' := by
    funext c
    have := hblk 0 c (pTrunc m a c)
    simp only [zero_mul, add_zero, decide_true] at this
    exact of_decide_eq_true this.symm
  have hshift : ∀ x c, pTrunc m a (c + x * s) = pTrunc m a (c + x * s') := by
    intro x c
    have := hblk x c (pTrunc m a (c + x * s))
    simp only [decide_true] at this
    rw [hP] at this ⊢
    exact of_decide_eq_true this.symm
  have hs : s = s' := by
    by_contra hne
    obtain ⟨y, y', hyy⟩ := (fact_3_3 m a).2
    apply hyy
    have hd : s' - s ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    set x := (y' - y) / (s' - s)
    have := hshift x (y - x * s)
    have e1 : y - x * s + x * s = y := by ring
    have e2 : y - x * s + x * s' = y' := by
      have : x * (s' - s) = y' - y := div_mul_cancel₀ _ hd
      linear_combination this
    rw [e1, e2] at this
    exact this
  subst hs
  have ha : a = a' := by
    funext j
    apply eq_of_dot
    intro b
    have := congrFun h (Sum.inr (s, j, b))
    simpa [concept] using this
  rw [ha]

end ExactLearningSeparation678.Randomized.Fact34

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.Fact34 in
theorem solution (m : Size) :
    Function.Injective (concept m) ∧ (conceptClass m).card = (t m) ^ (6 * (t m + 1)) := by
  refine ⟨inj m, ?_⟩
  unfold conceptClass
  rw [Finset.card_image_of_injective _ (inj m), Finset.card_univ]
  simp only [Parameters, Coeff, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_F]
  ring
