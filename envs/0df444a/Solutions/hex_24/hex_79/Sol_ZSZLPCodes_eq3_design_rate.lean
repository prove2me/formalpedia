-- Prove2me | solution 1 for ZSZLPCodes.eq3_design_rate
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:41:05.367482+00:00
-- url     : https://prove2.me/submissions/cf24b607-79fc-48bf-9830-99175812ce75

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_8b.hex_e1.Def_ZSZLPCodes_FiveBlock

open Matrix

open ZSZLPCodes

namespace P2M_24792930

variable {ℓ : ℕ} (A B C D : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))

theorem hx0 (a : Fin ℓ) (k : Fin 5) (c : Fin ℓ) :
    fiveBlockHX A B C D (0, a) (k, c) = (![A, 0, B, 0, Cᵀ] k) a c := rfl
theorem hx1 (a : Fin ℓ) (k : Fin 5) (c : Fin ℓ) :
    fiveBlockHX A B C D (1, a) (k, c) = (![0, A, 0, B, Dᵀ] k) a c := rfl
theorem hz0 (a : Fin ℓ) (k : Fin 5) (c : Fin ℓ) :
    fiveBlockHZ A B C D (0, a) (k, c) = (![C, D, 0, 0, Aᵀ] k) a c := rfl
theorem hz1 (a : Fin ℓ) (k : Fin 5) (c : Fin ℓ) :
    fiveBlockHZ A B C D (1, a) (k, c) = (![0, 0, C, D, Bᵀ] k) a c := rfl

theorem prod_apply (i j : Fin 2) (a b : Fin ℓ) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ) (i, a) (j, b) =
      ∑ k : Fin 5, ∑ c : Fin ℓ,
        fiveBlockHX A B C D (i, a) (k, c) * fiveBlockHZ A B C D (j, b) (k, c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem block00 (a b : Fin ℓ) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ) (0, a) (0, b) = (A * Cᵀ + Cᵀ * A) a b := by
  rw [prod_apply, Fin.sum_univ_five]
  simp only [hx0, hz0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem block01 (a b : Fin ℓ) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ) (0, a) (1, b) = (B * Cᵀ + Cᵀ * B) a b := by
  rw [prod_apply, Fin.sum_univ_five]
  simp only [hx0, hz1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem block10 (a b : Fin ℓ) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ) (1, a) (0, b) = (A * Dᵀ + Dᵀ * A) a b := by
  rw [prod_apply, Fin.sum_univ_five]
  simp only [hx1, hz0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem block11 (a b : Fin ℓ) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ) (1, a) (1, b) = (B * Dᵀ + Dᵀ * B) a b := by
  rw [prod_apply, Fin.sum_univ_five]
  simp only [hx1, hz1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add]

omit A B C D in
theorem add_eq_zero_iff_eq' (X Y : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) : X + Y = 0 ↔ X = Y := by
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    exact CharTwo.add_eq_zero.mp this
  · rintro rfl
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply]
    exact CharTwo.add_self_eq_zero _

theorem css_iff :
    fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ = 0 ↔
      (A * Cᵀ + Cᵀ * A = 0 ∧ B * Cᵀ + Cᵀ * B = 0 ∧ A * Dᵀ + Dᵀ * A = 0 ∧ B * Dᵀ + Dᵀ * B = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b
    · rw [← block00 A B C D a b, h]; rfl
    · rw [← block01 A B C D a b, h]; rfl
    · rw [← block10 A B C D a b, h]; rfl
    · rw [← block11 A B C D a b, h]; rfl
  · rintro ⟨h1, h2, h3, h4⟩
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j
    · exact (block00 A B C D a b).trans (by rw [h1]; rfl)
    · exact (block01 A B C D a b).trans (by rw [h2]; rfl)
    · exact (block10 A B C D a b).trans (by rw [h3]; rfl)
    · exact (block11 A B C D a b).trans (by rw [h4]; rfl)

theorem rank_HX_le : (fiveBlockHX A B C D).rank ≤ 2 * ℓ := by
  have := Matrix.rank_le_card_height (fiveBlockHX A B C D)
  simpa [Fintype.card_prod, Fintype.card_fin] using this

theorem rank_HZ_le : (fiveBlockHZ A B C D).rank ≤ 2 * ℓ := by
  have := Matrix.rank_le_card_height (fiveBlockHZ A B C D)
  simpa [Fintype.card_prod, Fintype.card_fin] using this

theorem dim_ge : (ℓ : ℤ) ≤ cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) := by
  have hX := rank_HX_le A B C D
  have hZ := rank_HZ_le A B C D
  unfold cssDim
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  omega

end P2M_24792930

theorem solution (ℓ : ℕ) (A B C D : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ = 0 ↔
        Commute A Cᵀ ∧ Commute B Cᵀ ∧ Commute A Dᵀ ∧ Commute B Dᵀ) ∧
      (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ = 0 →
        (ℓ : ℤ) ≤ cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) ∧
          (0 < ℓ → (1 / 5 : ℚ) ≤
            (cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) : ℚ) / (5 * ℓ : ℚ))) := by
  refine ⟨?_, fun _ => ⟨P2M_24792930.dim_ge A B C D, fun hℓ => ?_⟩⟩
  · rw [P2M_24792930.css_iff, P2M_24792930.add_eq_zero_iff_eq', P2M_24792930.add_eq_zero_iff_eq',
      P2M_24792930.add_eq_zero_iff_eq', P2M_24792930.add_eq_zero_iff_eq']
    rfl
  · have hk := P2M_24792930.dim_ge A B C D
    have hk' : (ℓ : ℚ) ≤ (cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) : ℚ) := by
      exact_mod_cast hk
    have hpos : (0 : ℚ) < 5 * ℓ := by
      have : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
      linarith
    rw [le_div_iff₀ hpos]
    linarith

