-- Prove2me | solution 1 for Chemla2026.pure_nash
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:38:07.094648+00:00
-- url     : https://prove2.me/submissions/335d0805-37db-447b-a073-4f3e954750f1

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs

open Chemla2026

theorem pn_payoff_formula (J : ℕ) (η : ℝ) (b : Profile (fun _ : Fin 2 => J)) (i j : Fin 2)
    (hij : i ≠ j) :
    payoff η b i = ((J : ℝ) - ((b i : ℕ) : ℝ)) * η *
      (if (b j : ℕ) ≤ (b i : ℕ) then
        1 / (((1 : ℕ) + (if (b j : ℕ) = (b i : ℕ) then 1 else 0) : ℕ) : ℝ) else 0) := by
  have htop : topIdx b = max (b i : ℕ) (b j) := by
    fin_cases i <;> fin_cases j <;> simp_all [topIdx, Fin.univ_succ, max_comm]
  unfold payoff winProb
  rw [htop]
  congr 1
  have hcard : ∀ P : Fin 2 → Prop, [DecidablePred P] →
      (Finset.univ.filter P).card = (if P i then 1 else 0) + (if P j then 1 else 0) := by
    intro P _
    rw [Finset.card_filter, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | rfl | exact add_comm _ _ | (simp at hij)
  rw [hcard]
  by_cases h1 : (b j : ℕ) ≤ (b i : ℕ)
  · have : max (b i : ℕ) (b j) = b i := max_eq_left h1
    simp only [this, if_true, h1]
  · have : max (b i : ℕ) (b j) = b j := by omega
    rw [this]
    have h3 : (b i : ℕ) ≠ b j := by omega
    simp [h3, h1]

theorem solution (J : ℕ) (η : ℝ) (hη : 0 < η) (hJ : 2 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun x => if x = ⟨J - 2, by omega⟩ then 1 else 0
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 = 0 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 = 0 ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = 2 * η := by
  intro p
  set x0 : Fin (J + 1) := ⟨J - 2, by omega⟩ with hx0
  let b0 : Profile (fun _ : Fin 2 => J) := fun _ => x0
  have hμ : ∀ b : Profile (fun _ : Fin 2 => J),
      p (b 0) * p (b 1) = if b = b0 then 1 else 0 := by
    intro b
    have : b = b0 ↔ b 0 = x0 ∧ b 1 = x0 := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [b0, h0, h1]
    by_cases h0 : b 0 = x0 <;> by_cases h1 : b 1 = x0 <;> simp [p, this, h0, h1, ← hx0]
  have hsum : ∀ g : Profile (fun _ : Fin 2 => J) → ℝ,
      ∑ b, p (b 0) * p (b 1) * g b = g b0 := by
    intro g
    simp_rw [hμ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- payoff at b0 is η, and any unilateral deviation yields at most η
  have hpay0 : ∀ i : Fin 2, payoff η b0 i = η := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    rw [pn_payoff_formula J η b0 i j hij]
    simp only [b0, hx0, le_refl, if_true]
    push_cast
    rw [Nat.cast_sub hJ]
    push_cast; ring
  have hdev : ∀ (i : Fin 2) (x : Fin (J + 1)), payoff η (Function.update b0 i x) i ≤ η := by
    intro i x
    obtain ⟨j, hij⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by fin_cases i <;> decide⟩
    rw [pn_payoff_formula J η _ i j hij]
    simp only [Function.update_self, Function.update_of_ne hij.symm, b0, hx0]
    have hxJ : (x : ℕ) ≤ J := Nat.lt_succ_iff.mp x.isLt
    by_cases hle : J - 2 ≤ (x : ℕ)
    · simp only [hle, if_true]
      by_cases heq : J - 2 = (x : ℕ)
      · simp only [heq, if_true]
        rw [← heq, Nat.cast_sub hJ]; push_cast; nlinarith
      · simp only [heq, if_false]
        have hx1 : J - 1 ≤ (x : ℕ) := by omega
        have : ((J : ℝ) - (x : ℕ)) ≤ 1 := by
          have : (J : ℝ) ≤ (x : ℕ) + 1 := by exact_mod_cast (by omega : J ≤ (x : ℕ) + 1)
          linarith
        have h0 : (0 : ℝ) ≤ (J : ℝ) - (x : ℕ) := by
          have : ((x : ℕ) : ℝ) ≤ J := by exact_mod_cast hxJ
          linarith
        norm_num
        nlinarith
    · simp only [hle, if_false, mul_zero]; linarith
  have hgap : ∀ i : Fin 2,
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) i = 0 := by
    intro i
    unfold swapGap swapGain
    simp_rw [hsum]
    apply le_antisymm
    · apply ciSup_le
      intro φ
      have := hdev i (φ (b0 i)); rw [hpay0] at ⊢; linarith
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove id ?_
      simp
  refine ⟨⟨fun b => ?_, ?_⟩, hgap 0, hgap 1, ?_⟩
  · show 0 ≤ p (b 0) * p (b 1)
    rw [hμ]; split_ifs <;> norm_num
  · have := hsum (fun _ => 1); simpa using this
  · unfold shortfall
    rw [hsum (fun b => max ((J : ℝ) * η - (topIdx b : ℝ) * η) 0)]
    have ht : topIdx b0 = J - 2 := by simp [topIdx, Fin.univ_succ, b0, hx0]
    rw [ht, Nat.cast_sub hJ]
    push_cast
    rw [max_eq_left (by linarith)]
    ring
