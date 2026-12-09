-- Prove2me | solution 1 for BoundInfo.lemma_H_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:35:36.067163+00:00
-- url     : https://prove2.me/submissions/e5e4b853-1bb3-4ae3-a38c-9d3adaebf6c0

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false
open Classical
set_option autoImplicit false

open Classical

/-- The two-point law: `U` uniform on `{0,1}` and `T = t₀` if `U = 0`, `T = t₁` if `U = 1`. -/
noncomputable def biLaw {T : Type*} (t₀ t₁ : T) : Fin 2 × T → ℝ :=
  fun ut => if ut.2 = ![t₀, t₁] ut.1 then 1 / 2 else 0

theorem biLaw_isLaw {T : Type*} [Fintype T] (t₀ t₁ : T) : BoundInfo.IsLaw (biLaw t₀ t₁) := by
  refine ⟨fun a => by unfold biLaw; split_ifs <;> norm_num, ?_⟩
  simp [biLaw, Fintype.sum_prod_type]

theorem biLaw_push {T Z : Type*} [Fintype T] (t₀ t₁ : T) (W : T → Z → ℝ) :
    BoundInfo.pushChannel (biLaw t₀ t₁) W = fun uz => 1 / 2 * W (![t₀, t₁] uz.1) uz.2 := by
  funext uz
  simp [BoundInfo.pushChannel, biLaw]

theorem bi_mi {T Z : Type*} [Fintype Z] (W : T → Z → ℝ) (t₀ t₁ : T)
    (h₀ : ∑ z, W t₀ z = 1) (h₁ : ∑ z, W t₁ z = 1) :
    BoundInfo.mutualInfo (fun uz : Fin 2 × Z => 1 / 2 * W (![t₀, t₁] uz.1) uz.2) =
      (∑ z, (Real.negMulLog ((W t₀ z + W t₁ z) / 2) -
        (Real.negMulLog (W t₀ z) + Real.negMulLog (W t₁ z)) / 2)) / Real.log 2 := by
  have hm : ∀ x : ℝ, Real.negMulLog (1 / 2 * x) =
      1 / 2 * Real.negMulLog x + x * Real.negMulLog (1 / 2) := fun x => by
    rw [Real.negMulLog_mul]; ring
  simp only [BoundInfo.mutualInfo, BoundInfo.entropy, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum, h₀, h₁, hm,
    Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, h₀, h₁]
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  ring_nf
  rw [h₀, h₁, Real.negMulLog_one]
  have e2 : ∀ x, (W t₀ x * (1 / 2) + W t₁ x * (1 / 2)).negMulLog =
      1 / 2 * (W t₀ x + W t₁ x).negMulLog + (W t₀ x + W t₁ x) * (1 / 2 : ℝ).negMulLog :=
    fun x => by rw [← hm]; ring_nf
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h₀, h₁]
  ring

theorem bi_gap_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2 := by
  have := Real.strictConcaveOn_negMulLog.concaveOn.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at this
  linarith

theorem bi_gap_pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    0 < Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2 := by
  have := Real.strictConcaveOn_negMulLog.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) hab
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * a + 1 / 2 * b = (a + b) / 2 := by ring
  rw [e] at this
  linarith

theorem bi_rows_eq {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (f : T → Z) (WJ : T → J → ℝ) (hJ : BoundInfo.IsChannel WJ)
    (h : BoundInfo.LessNoisy (BoundInfo.detChannel f) WJ) (t₀ t₁ : T) (hf : f t₀ = f t₁) :
    WJ t₀ = WJ t₁ := by
  have hle := h 2 (biLaw t₀ t₁) (biLaw_isLaw t₀ t₁)
  have hdet : ∀ t, ∑ z, BoundInfo.detChannel f t z = 1 := fun t => by
    simp [BoundInfo.detChannel]
  rw [biLaw_push, biLaw_push, bi_mi _ _ _ (hJ t₀).2 (hJ t₁).2, bi_mi _ _ _ (hdet t₀) (hdet t₁)] at hle
  have hrow : BoundInfo.detChannel f t₀ = BoundInfo.detChannel f t₁ := by
    funext z; simp [BoundInfo.detChannel, hf]
  rw [hrow] at hle
  have h0 : ∀ z, Real.negMulLog ((BoundInfo.detChannel f t₁ z + BoundInfo.detChannel f t₁ z) / 2) -
      (Real.negMulLog (BoundInfo.detChannel f t₁ z) +
        Real.negMulLog (BoundInfo.detChannel f t₁ z)) / 2 = 0 := fun z => by
    rw [← two_mul, mul_div_cancel_left₀ _ (two_ne_zero)]; ring
  simp only [h0, Finset.sum_const_zero, zero_div] at hle
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ j, (Real.negMulLog ((WJ t₀ j + WJ t₁ j) / 2) -
      (Real.negMulLog (WJ t₀ j) + Real.negMulLog (WJ t₁ j)) / 2) ≤ 0 := by
    have := (div_le_iff₀ hlog).1 hle
    simpa using this
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ Real.negMulLog ((WJ t₀ j + WJ t₁ j) / 2) -
      (Real.negMulLog (WJ t₀ j) + Real.negMulLog (WJ t₁ j)) / 2 :=
    fun j _ => bi_gap_nonneg _ _ ((hJ t₀).1 j) ((hJ t₁).1 j)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm hsum (Finset.sum_nonneg hnn))
  funext j
  by_contra hne
  have := bi_gap_pos _ _ ((hJ t₀).1 j) ((hJ t₁).1 j) hne
  rw [hz j (Finset.mem_univ _)] at this
  exact lt_irrefl _ this

theorem solution {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J] [Nonempty J]
    (f : T → Z) (WJ : T → J → ℝ) (hJ : BoundInfo.IsChannel WJ)
    (h : BoundInfo.LessNoisy (BoundInfo.detChannel f) WJ) :
    ∃ ρ : Z → J → ℝ, BoundInfo.IsChannel ρ ∧ ∀ t, WJ t = ρ (f t) := by
  let j₀ : J := Classical.arbitrary J
  refine ⟨fun z => if hz : ∃ t, f t = z then WJ hz.choose else fun j => if j = j₀ then 1 else 0,
    ?_, ?_⟩
  · intro z
    by_cases hz : ∃ t, f t = z
    · simp only [hz, dif_pos]
      exact hJ _
    · simp only [hz, dif_neg, not_false_eq_true]
      refine ⟨fun j => by split_ifs <;> norm_num, by simp⟩
  · intro t
    have hz : ∃ t', f t' = f t := ⟨t, rfl⟩
    simp only [hz, dif_pos]
    exact bi_rows_eq f WJ hJ h t hz.choose hz.choose_spec.symm
