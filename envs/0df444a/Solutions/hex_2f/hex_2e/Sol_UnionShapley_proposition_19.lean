-- Prove2me | solution 1 for UnionShapley.proposition_19
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:16:23.337468+00:00
-- url     : https://prove2.me/submissions/de0e99a6-9f5a-4061-986b-8a53d51f04fa

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 19, with both conclusion equalities. -/
theorem _root_.solution (φ φhat : GroupValue)
    (hcorr : Corresponding φ φhat)
    (hφ : ExtendsPlayerValue φ shapleyValue)
    (hφhat : ExtendsPlayerValue φhat shapleyValue)
    (hdecomp : ∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φ N v {i, j} + φhat N v {i, j} = shapleyValue N v i + shapleyValue N v j) :
    (∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φ N v {i, j} = unionShapley N v {i, j}) ∧
    (∀ (N : Finset ℕ) (v : Game) (i j : ℕ), i ∈ N → j ∈ N →
      φhat N v {i, j} = intersectionShapley N v {i, j}) := by
  obtain ⟨p, _hp, hrepφ, hrepφhat⟩ := hcorr
  have hdiv_res : ∀ (N : Finset ℕ) (v : Game) (T : Finset ℕ), T ⊆ N →
      dividend (restrictGame N v) T = dividend v T := by
    intro N v T hTN
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUN : U ⊆ N := (Finset.mem_powerset.mp hU).trans hTN
    simp [Finset.inter_eq_left.mpr hUN]
  have hdiv_unam : ∀ (N : Finset ℕ), N.Nonempty → ∀ T ∈ N.powerset,
      dividend (unanimity N) T = if T = N then 1 else 0 := by
    intro N hNne T hTN
    rw [Finset.mem_powerset] at hTN
    unfold dividend unanimity
    dsimp only
    split_ifs with hEq
    · rw [hEq, Finset.sum_eq_single N]
      · simp [hNne]
      · intro U hU hUN
        have hnot : ¬ N ⊆ U := fun hNU => hUN (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) hNU)
        simp [hnot]
      · intro hNmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNmem
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hnot : ¬ N ⊆ U := fun hNU => hEq (Finset.Subset.antisymm hTN (hNU.trans (Finset.mem_powerset.mp hU)))
      simp [hnot]
  have hsv_unam : ∀ (N : Finset ℕ) (i : ℕ), i ∈ N → shapleyValue N (unanimity N) i = 1 / (N.card : ℝ) := by
    intro N i hi
    have hNne : N.Nonempty := ⟨i, hi⟩
    unfold shapleyValue PlayerValue.ofFormula
    dsimp only
    rw [Finset.sum_eq_single N]
    · rw [hdiv_res N _ N Finset.Subset.rfl, hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl)]
      simp
    · intro T hT hTN
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [hdiv_res N _ T hT.1, hdiv_unam N hNne T (Finset.mem_powerset.mpr hT.1), if_neg hTN, zero_div]
    · intro hNmem
      exfalso; apply hNmem
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.rfl, hi⟩
  have hp1 : ∀ t, 1 ≤ t → p t 1 = 1 / (t : ℝ) := by
    intro t ht
    let N : Finset ℕ := Finset.range t
    have hNcard : N.card = t := Finset.card_range t
    have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : 0 ∈ N := Finset.mem_range.mpr (by omega)
    have hEq := hφ N (unanimity N) 0 h0
    rw [hsv_unam N 0 h0, hNcard, hrepφ N (unanimity N) {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0)] at hEq
    rw [Finset.sum_eq_single N] at hEq
    · have h0N : ({0} ∩ N : Finset ℕ) = {0} := by ext x; simp [h0]
      rw [hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, h0N, Finset.card_singleton, hNcard, mul_one] at hEq
      exact hEq
    · intro T hT hTN
      rw [Finset.mem_filter] at hT
      rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
    · intro hNmem
      exfalso; apply hNmem
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.rfl, ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 0, h0⟩⟩⟩
  have hp2 : ∀ t, 2 ≤ t → p t 2 = 1 / (t : ℝ) := by
    intro t ht
    let N : Finset ℕ := Finset.range t
    have hNcard : N.card = t := Finset.card_range t
    have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : 0 ∈ N := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ N := Finset.mem_range.mpr (by omega)
    have h01 : ({0, 1} : Finset ℕ) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h01ne : ({0, 1} : Finset ℕ).Nonempty := ⟨0, Finset.mem_insert_self 0 {1}⟩
    have h01card : ({0, 1} : Finset ℕ).card = 2 := by decide
    have hEq := hdecomp N (unanimity N) 0 1 h0 h1
    rw [hsv_unam N 0 h0, hsv_unam N 1 h1, hNcard,
        hrepφ N (unanimity N) {0, 1} h01 h01ne,
        hrepφhat N (unanimity N) {0, 1} h01 h01ne] at hEq
    have hA : ∑ T ∈ N.powerset.filter (fun T => ({0, 1} ∩ T).Nonempty),
        p T.card ({0, 1} ∩ T).card * dividend (unanimity N) T = p t 2 := by
      rw [Finset.sum_eq_single N]
      · rw [Finset.inter_eq_left.mpr h01, h01card, hNcard,
            hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, mul_one]
      · intro T hT hTN
        rw [Finset.mem_filter] at hT
        rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
      · intro hNmem
        exfalso; apply hNmem
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.rfl, ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self 0 {1}, h0⟩⟩⟩
    have hB : ∑ T ∈ N.powerset.filter (fun T => {0, 1} ⊆ T),
        p T.card ({0, 1} : Finset ℕ).card * dividend (unanimity N) T = p t 2 := by
      rw [Finset.sum_eq_single N]
      · rw [h01card, hNcard,
            hdiv_unam N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, mul_one]
      · intro T hT hTN
        rw [Finset.mem_filter] at hT
        rw [hdiv_unam N hNne T hT.1, if_neg hTN, mul_zero]
      · intro hNmem
        exfalso; apply hNmem
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.rfl, h01⟩
    rw [hA, hB] at hEq
    linarith
  constructor
  · intro N v i j hi hj
    have hij_sub : ({i, j} : Finset ℕ) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hij_ne : ({i, j} : Finset ℕ).Nonempty := ⟨i, Finset.mem_insert_self i {j}⟩
    rw [hrepφ N v {i, j} hij_sub hij_ne]
    unfold unionShapley GroupValue.ofFormula
    dsimp only
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hdiv_res N v T hT.1]
    have hpos : 1 ≤ ({i, j} ∩ T).card := Finset.card_pos.mpr hT.2
    have hle2 : ({i, j} ∩ T).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_le_two)
    have hleT : ({i, j} ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
    have hpeq : p T.card ({i, j} ∩ T).card = 1 / (T.card : ℝ) := by
      interval_cases hq : ({i, j} ∩ T).card
      · exact hp1 T.card (by omega)
      · exact hp2 T.card (by omega)
    rw [hpeq]; ring
  · intro N v i j hi hj
    have hij_sub : ({i, j} : Finset ℕ) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hij_ne : ({i, j} : Finset ℕ).Nonempty := ⟨i, Finset.mem_insert_self i {j}⟩
    rw [hrepφhat N v {i, j} hij_sub hij_ne]
    unfold intersectionShapley GroupValue.ofFormula
    dsimp only
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hdiv_res N v T hT.1]
    have hpos : 1 ≤ ({i, j} : Finset ℕ).card := Finset.card_pos.mpr hij_ne
    have hle2 : ({i, j} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hleT : ({i, j} : Finset ℕ).card ≤ T.card := Finset.card_le_card hT.2
    have hpeq : p T.card ({i, j} : Finset ℕ).card = 1 / (T.card : ℝ) := by
      interval_cases hq : ({i, j} : Finset ℕ).card
      · exact hp1 T.card (by omega)
      · exact hp2 T.card (by omega)
    rw [hpeq]; ring

end UnionShapley

