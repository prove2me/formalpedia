-- Prove2me | solution 1 for SmallBiasPRF.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:24:07.064459+00:00
-- url     : https://prove2.me/submissions/319bbfc6-24c9-42c6-a306-52f77b4b2f01

import Mathlib
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_93.hex_f5.Def_SmallBiasPRF_basicF
import Definitions.hex_27.hex_f3.Def_SmallBiasPRF_KB

set_option autoImplicit false

namespace SB11
open SmallBiasPRF

lemma ps_add (x y : ZMod 2) : paritySign (x + y) = paritySign x * paritySign y := by
  unfold paritySign
  have key : ∀ x y : ZMod 2, (x + y).val % 2 = (x.val + y.val) % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two (n := (x + y).val), key, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma ps_zero : paritySign 0 = 1 := by
  unfold paritySign; simp

lemma ps_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    paritySign (∑ a ∈ s, f a) = ∏ a ∈ s, paritySign (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ps_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ps_add, ih]

lemma ps_mod (r : ZMod 3) : paritySign (mod3mod2 r) = (-1 : ℝ) ^ r.val := by
  unfold paritySign mod3mod2
  have key : ∀ r : ZMod 3, (((r.val % 2 : ℕ) : ZMod 2)).val % 2 = r.val % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two]

lemma state_eq {n m₁ m₂ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) (j : Fin m₂)
    (a : A) : prefixState w (mapSel π (H a.1)) j = stateVec H A π w j a := by
  unfold prefixState stateVec mapSel
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma pt {n m₁ m₂ : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (A : Finset (Fin n → ZMod 2)) (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂))
    (π : Fin m₂ → Fin m₁) (w : Fin m₂ → ZMod 3) :
    uavg (fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a)) =
      ∏ j : Fin m₂, Lambda (activeSet A Sfam j) (stateVec H A π w j) := by
  classical
  have hz : ∀ z : Fin m₂ → ZMod 3, paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a) =
      ∏ j : Fin m₂, ∏ a ∈ activeSet A Sfam j,
        (-1 : ℝ) ^ (stateVec H A π w j a + z j).val := by
    intro z
    rw [ps_sum, ← Finset.prod_attach]
    have h1 : ∀ a : A, paritySign (basicFS H (Sfam a.1) π w z a.1) =
        ∏ j ∈ Sfam a.1, (-1 : ℝ) ^ (stateVec H A π w j a + z j).val := by
      intro a
      unfold basicFS GS
      rw [ps_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      unfold G
      rw [ps_mod, state_eq]
    rw [Finset.prod_congr rfl fun a _ => h1 a]
    refine Finset.prod_comm' ?_
    intro a j
    unfold activeSet
    simp
  unfold uavg
  simp only [hz]
  have hp := Finset.prod_univ_sum (fun _ : Fin m₂ => (Finset.univ : Finset (ZMod 3)))
    (fun j ρ => ∏ a ∈ activeSet A Sfam j, (-1 : ℝ) ^ (stateVec H A π w j a + ρ).val)
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  unfold Lambda
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [div_eq_inv_mul, one_div, inv_pow]

end SB11

open SmallBiasPRF in
theorem solution (n m₁ m₂ : ℕ) [NeZero n] [NeZero m₁] [NeZero m₂]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (A : Finset (Fin n → ZMod 2))
    (Sfam : (Fin n → ZMod 2) → Finset (Fin m₂)) (ν : PMF (Fin m₂ → Fin m₁)) :
    pmfExp ν (fun π => uavg fun w : Fin m₂ → ZMod 3 =>
        |uavg fun z : Fin m₂ → ZMod 3 => paritySign (∑ a ∈ A, basicFS H (Sfam a) π w z a)|) =
      pmfExp ν (fun π => uavg fun w : Fin m₂ → ZMod 3 =>
        ∏ j : Fin m₂, |Lambda (activeSet A Sfam j) (stateVec H A π w j)|) := by
  simp only [SB11.pt, Finset.abs_prod]
