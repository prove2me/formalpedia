-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.walsh_fourier_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:58.390575+00:00
-- url     : https://prove2.me/submissions/22ff1092-3843-4cd5-abb1-0861c7830097

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.FIaux
theorem sgn_add (a b : ZMod 2) :
    ((-1 : ℂ) ^ (a + b).val) = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]
theorem sgn_sum {ι : Type*} (S : Finset ι) (c : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ j ∈ S, c j).val = ∏ j ∈ S, (-1 : ℂ) ^ (c j).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, sgn_add, ih]
theorem char_sum_one (a : ZMod 2) :
    ∑ b : ZMod 2, (-1 : ℂ) ^ (a * b).val = if a = 0 then 2 else 0 := by
  have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hsum : ∀ f : ZMod 2 → ℂ, ∑ w : ZMod 2, f w = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [hsum]
  rcases h2 a with rfl | rfl
  · simp; norm_num
  · simp [show (1 : ZMod 2).val = 1 from rfl, show (1 : ZMod 2) ≠ 0 by decide]
theorem char_sum {n : ℕ} (w : Fin n → ZMod 2) :
    ∑ z : Fin n → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ z).val =
      if w = 0 then (Fintype.card (Fin n → ZMod 2) : ℂ) else 0 := by
  have h1 : ∀ z : Fin n → ZMod 2, (-1 : ℂ) ^ (w ⬝ᵥ z).val = ∏ j, (-1 : ℂ) ^ (w j * z j).val := by
    intro z; rw [dotProduct, sgn_sum]
  simp only [h1]
  have h3 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun j b => (-1 : ℂ) ^ (w j * b).val)
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  simp only [char_sum_one]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hw : w = 0
  · subst hw; simp [ZMod.card]
  · have : ¬ ∀ i, w i = 0 := fun h => hw (funext h)
    simp [this, hw]
theorem inversion {n k : ℕ} (f : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2) :
    ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) •
        ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • f y) = f x := by
  have hc : (Fintype.card (Fin n → ZMod 2) : ℂ) ≠ 0 := by
    simp [ZMod.card]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ y : Fin n → ZMod 2,
      ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val * ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
        (-1 : ℂ) ^ (z ⬝ᵥ y).val)) • f y =
      (if y = x then (1 : ℂ) else 0) • f y := by
    intro y
    rw [← Finset.sum_smul]
    congr 1
    have : ∀ z : Fin n → ZMod 2, (-1 : ℂ) ^ (x ⬝ᵥ z).val * ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
        (-1 : ℂ) ^ (z ⬝ᵥ y).val) =
        (Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ * (-1 : ℂ) ^ ((x + y) ⬝ᵥ z).val := by
      intro z
      rw [add_dotProduct, sgn_add, dotProduct_comm z y]; ring
    simp only [this, ← Finset.mul_sum, char_sum]
    have hxy : (x + y = 0) ↔ (y = x) := by
      constructor
      · intro h; funext i; have := congrFun h i; simp at this
        have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact h2 _ _ this
      · intro h; subst h; funext i; simp [CharTwo.add_self_eq_zero]
    by_cases h : y = x
    · rw [if_pos (hxy.2 h), if_pos h, inv_mul_cancel₀ hc]
    · rw [if_neg (fun h' => h (hxy.1 h')), if_neg h, mul_zero]
  simp only [hterm, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end QuantumOnePCA369.PauliPCA.FIaux
open Matrix in
theorem solution :
    ∀ {n k : ℕ} (f : (Fin n → ZMod 2) → Fin k → ℂ) (x : Fin n → ZMod 2), ∑ z, ((-1 : ℂ) ^ (x ⬝ᵥ z).val) • ((Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ • ∑ y, ((-1 : ℂ) ^ (z ⬝ᵥ y).val) • f y) = f x := by
  intro n k f x
  exact QuantumOnePCA369.PauliPCA.FIaux.inversion f x
