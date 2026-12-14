-- Prove2me | solution 1 for ZSZLPCodes.eq14_full_rank
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:20:06.180148+00:00
-- url     : https://prove2.me/submissions/c9a643e3-28a5-4d86-a466-d5536668a312

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode

open Matrix

open ZSZLPCodes

namespace P2M_0a79dfed

/-- Full row rank gives linearly independent rows. -/
theorem li_of_rank {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (ZMod 2))
    (h : M.rank = Fintype.card m) : LinearIndependent (ZMod 2) M.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← h, Matrix.rank_eq_finrank_span_row]
  rfl

/-- If the rows of `(A B)` are independent, so are the rows of the five-block `H_X`. -/
theorem li_HX {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι (ZMod 2))
    (h : LinearIndependent (ZMod 2) (fun i : ι => (fun c : Fin 2 × ι => (![A, B] c.1) i c.2))) :
    LinearIndependent (ZMod 2) (fiveBlockHX A B C D).row := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro x hx
  have e : ∀ q : Fin 5, ∀ g : ι, ∑ i, x (0, i) * (![A, 0, B, 0, Cᵀ] q) i g +
      ∑ i, x (1, i) * (![0, A, 0, B, Dᵀ] q) i g = 0 := by
    intro q g
    have := congrFun hx (q, g)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at this
    exact this
  have hA0 : ∀ g, ∑ i, x (0, i) * A i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * A i g + ∑ i, x (1, i) * (0 : Matrix ι ι (ZMod 2)) i g = 0 := e 0 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h'
  have hB0 : ∀ g, ∑ i, x (0, i) * B i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * B i g + ∑ i, x (1, i) * (0 : Matrix ι ι (ZMod 2)) i g = 0 := e 2 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h'
  have hA1 : ∀ g, ∑ i, x (1, i) * A i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * (0 : Matrix ι ι (ZMod 2)) i g + ∑ i, x (1, i) * A i g = 0 := e 1 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using h'
  have hB1 : ∀ g, ∑ i, x (1, i) * B i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * (0 : Matrix ι ι (ZMod 2)) i g + ∑ i, x (1, i) * B i g = 0 := e 3 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using h'
  have h0 := h (fun i => x (0, i)) (by
    funext ⟨k, g⟩
    rw [Finset.sum_apply]
    fin_cases k
    · exact hA0 g
    · exact hB0 g)
  have h1 := h (fun i => x (1, i)) (by
    funext ⟨k, g⟩
    rw [Finset.sum_apply]
    fin_cases k
    · exact hA1 g
    · exact hB1 g)
  rintro ⟨j, i⟩
  fin_cases j
  · exact h0 i
  · exact h1 i

/-- If the rows of `(C D)` are independent, so are the rows of the five-block `H_Z`. -/
theorem li_HZ {ι : Type*} [Fintype ι] (A B C D : Matrix ι ι (ZMod 2))
    (h : LinearIndependent (ZMod 2) (fun i : ι => (fun c : Fin 2 × ι => (![C, D] c.1) i c.2))) :
    LinearIndependent (ZMod 2) (fiveBlockHZ A B C D).row := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro x hx
  have e : ∀ q : Fin 5, ∀ g : ι, ∑ i, x (0, i) * (![C, D, 0, 0, Aᵀ] q) i g +
      ∑ i, x (1, i) * (![0, 0, C, D, Bᵀ] q) i g = 0 := by
    intro q g
    have := congrFun hx (q, g)
    rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at this
    exact this
  have hC0 : ∀ g, ∑ i, x (0, i) * C i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * C i g + ∑ i, x (1, i) * (0 : Matrix ι ι (ZMod 2)) i g = 0 := e 0 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h'
  have hD0 : ∀ g, ∑ i, x (0, i) * D i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * D i g + ∑ i, x (1, i) * (0 : Matrix ι ι (ZMod 2)) i g = 0 := e 1 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h'
  have hC1 : ∀ g, ∑ i, x (1, i) * C i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * (0 : Matrix ι ι (ZMod 2)) i g + ∑ i, x (1, i) * C i g = 0 := e 2 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using h'
  have hD1 : ∀ g, ∑ i, x (1, i) * D i g = 0 := fun g => by
    have h' : ∑ i, x (0, i) * (0 : Matrix ι ι (ZMod 2)) i g + ∑ i, x (1, i) * D i g = 0 := e 3 g
    simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using h'
  have h0 := h (fun i => x (0, i)) (by
    funext ⟨k, g⟩
    rw [Finset.sum_apply]
    fin_cases k
    · exact hC0 g
    · exact hD0 g)
  have h1 := h (fun i => x (1, i)) (by
    funext ⟨k, g⟩
    rw [Finset.sum_apply]
    fin_cases k
    · exact hC1 g
    · exact hD1 g)
  rintro ⟨j, i⟩
  fin_cases j
  · exact h0 i
  · exact h1 i

end P2M_0a79dfed

theorem solution {G : Type*} [Group G] [Fintype G] (a b c d : GA G)
    (hl : (Hleft a b).rank = Fintype.card G) (hr : (Hright c d).rank = Fintype.card G) :
    (lpHX a b c d).rank = 2 * (Hleft a b).rank ∧
      (lpHX a b c d).rank = 2 * Fintype.card G ∧
      (lpHZ a b c d).rank = 2 * (Hright c d).rank ∧
      (lpHZ a b c d).rank = 2 * Fintype.card G ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = Fintype.card G ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = classicalDim (Hleft a b) ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = classicalDim (Hright c d) := by
  have hX : (lpHX a b c d).rank = 2 * Fintype.card G := by
    have h1 : (lpHX a b c d).rank = Fintype.card (Fin 2 × G) :=
      (P2M_0a79dfed.li_HX (leftReg a) (leftReg b) (rightReg c) (rightReg d)
        (P2M_0a79dfed.li_of_rank (Hleft a b) hl)).rank_matrix
    rw [h1, Fintype.card_prod, Fintype.card_fin]
  have hZ : (lpHZ a b c d).rank = 2 * Fintype.card G := by
    have h1 : (lpHZ a b c d).rank = Fintype.card (Fin 2 × G) :=
      (P2M_0a79dfed.li_HZ (leftReg a) (leftReg b) (rightReg c) (rightReg d)
        (P2M_0a79dfed.li_of_rank (Hright c d) hr)).rank_matrix
    rw [h1, Fintype.card_prod, Fintype.card_fin]
  refine ⟨by rw [hX, hl], hX, by rw [hZ, hr], hZ, ?_, ?_, ?_⟩
  · unfold cssDim
    rw [hX, hZ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · unfold cssDim classicalDim
    rw [hX, hZ, hl, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  · unfold cssDim classicalDim
    rw [hX, hZ, hr, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring

