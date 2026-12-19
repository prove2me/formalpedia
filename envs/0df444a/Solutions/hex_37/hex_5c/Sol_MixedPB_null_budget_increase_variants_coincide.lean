-- Prove2me | solution 1 for MixedPB.null_budget_increase_variants_coincide
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:46:10.059911+00:00
-- url     : https://prove2.me/submissions/c07996f2-3dcb-4dbf-8700-3629c7cb92f9

import Theorems.hex_f0.hex_2f.Thm_MixedPB_null_rebalanced_uniform
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (b bx : Fin n → ℝ)
    (hpost : IsExPostIncrease I P₀ α β x (fun _ => 0) b bx) :
    IsIntermediateIncrease I P₀ α β x (fun _ => 0) bx ∧
      IsExAnteIncrease I P₀ α β x (fun _ => 0) bx := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  obtain ⟨⟨_, hfeas, hreb⟩, rfl⟩ := hpost
  have hunif := null_rebalanced_uniform I α hα b hreb
  set L := IncreasedShare I α β x * I.budget / n with hL
  have hL0 : 0 ≤ L := by
    rw [hL]; unfold IncreasedShare
    have : 0 ≤ (x : ℝ) * β / I.budget := div_nonneg (mul_nonneg (Nat.cast_nonneg x) hβ) hB.le
    exact div_nonneg (mul_nonneg (by linarith) hB.le) hn.le
  have hval : ∀ i, b i + (x : ℝ) * β / n = max 0 (L - (fun (_ : Fin n) => (0 : ℝ)) i) := by
    intro i
    simp only [sub_zero]
    rw [max_eq_right hL0, hunif i, hL]
    unfold IncreasedShare
    field_simp
  have hsum : ∑ i, (fun i => b i + (x : ℝ) * β / n) i = IncreasedShare I α β x * I.budget := by
    simp only [hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold IncreasedShare
    field_simp
  obtain ⟨hreb', -⟩ := rebalancing_water_filling_is_optimal I (IncreasedShare I α β x)
    (fun _ => 0) (fun i => b i + (x : ℝ) * β / n) L hval hsum ⟨⟨0, I.n_pos⟩, hL0⟩
  have hαx : 0 ≤ IncreasedShare I α β x := by
    unfold IncreasedShare
    have : 0 ≤ (x : ℝ) * β / I.budget := div_nonneg (mul_nonneg (Nat.cast_nonneg x) hβ) hB.le
    linarith
  exact ⟨⟨hfeas, hreb'⟩, ⟨hαx, hfeas, hreb'⟩⟩
