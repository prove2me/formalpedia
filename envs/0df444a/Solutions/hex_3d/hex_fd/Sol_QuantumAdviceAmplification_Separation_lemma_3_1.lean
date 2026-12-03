-- Prove2me | solution 1 for QuantumAdviceAmplification.Separation.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:44.552251+00:00
-- url     : https://prove2.me/submissions/30df5e66-f22c-4788-a4f5-7b6591576dc9

import Definitions.hex_15.hex_df.Def_QuantumAdviceAmplification_Separation_codes

set_option autoImplicit false
noncomputable section
open QuantumAdviceAmplification.Separation

private theorem p2m_getBit_eq {n : ℕ} (x : Bits n) (i : ℕ) (hi : i < n) :
    getBit x i = x ⟨i, hi⟩ := by
  simp [getBit, vectorList, hi]

private theorem p2m_b2f_decide (a : ZMod 2) : b2f (decide (a = 1)) = a := by
  have h : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with rfl | rfl <;> rfl

private theorem p2m_b2f_injective : Function.Injective b2f := by
  decide

private theorem p2m_zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

theorem solution (S : BlockShape) (t : Bits (S.ell - 1)) (w : Bits S.ell) :
    w ∈ toeplitzCode S t ↔ syndrome S t w = 0 := by
  have hsys (u : Bits S.d) (j : Fin S.d) :
      getBit (codeword S t u) j.val = u j := by
    rw [p2m_getBit_eq _ _ (by have := j.isLt; unfold BlockShape.ell; omega)]
    simp [codeword, j.isLt]
  have hpar (u : Bits S.d) (i : Fin S.q) :
      getBit (codeword S t u) (S.d + i.val) =
        decide ((∑ j : Fin S.d, toeplitz S t i j * b2f (u j)) = 1) := by
    rw [p2m_getBit_eq _ _ (by have := i.isLt; unfold BlockShape.ell; omega)]
    simp [codeword]
  constructor
  · rintro ⟨u, rfl⟩
    funext i
    change (∑ j : Fin S.d, toeplitz S t i j * b2f (getBit (codeword S t u) j.val)) +
      b2f (getBit (codeword S t u) (S.d + i.val)) = 0
    simp only [hsys, hpar, p2m_b2f_decide]
    exact p2m_zmod2_add_self _
  · intro hw
    let u : Bits S.d := fun j => getBit w j.val
    refine ⟨u, ?_⟩
    funext p
    by_cases hp : p.val < S.d
    · simp only [codeword, dif_pos hp]
      exact p2m_getBit_eq w p.val p.isLt
    · have hi : p.val - S.d < S.q := by
        have := p.isLt
        unfold BlockShape.ell at this
        omega
      let i : Fin S.q := ⟨p.val - S.d, hi⟩
      have hp_eq : S.d + i.val = p.val := by dsimp [i]; omega
      have heq := congrFun hw i
      change (∑ j : Fin S.d, toeplitz S t i j * b2f (u j)) +
        b2f (getBit w (S.d + i.val)) = 0 at heq
      have hsum : (∑ j : Fin S.d, toeplitz S t i j * b2f (u j)) =
          b2f (getBit w (S.d + i.val)) := by
        calc
          _ = -b2f (getBit w (S.d + i.val)) := eq_neg_of_add_eq_zero_left heq
          _ = _ := ZMod.neg_eq_self_mod_two _
      apply p2m_b2f_injective
      simp only [codeword, dif_neg hp]
      change b2f (decide ((∑ j : Fin S.d, toeplitz S t i j * b2f (u j)) = 1)) = _
      rw [p2m_b2f_decide, hsum, hp_eq, p2m_getBit_eq w p.val p.isLt]

