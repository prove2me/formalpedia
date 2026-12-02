-- Prove2me | solution 1 for OpaquePricing.Dominance.Supplement.lemma_7
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:47:53.146942+00:00
-- url     : https://prove2.me/submissions/931bcf54-1f76-4117-9880-391c19f06b4a

import Definitions.hex_aa.hex_45.Def_OpaquePricing_Dominance_Supplement_Harmonic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open OpaquePricing.Dominance.Supplement

theorem solution : ¬ (∀ {N : ℕ} (hN : 2 ≤ N) (x : Fin (N - 1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1) (C : ℝ) (hC : 0 ≤ C),
    (1 + C * ∑ i, ((i.val : ℝ) + 1) * x i) / (1 + C * weightedTailMax x) ≤
      (1 + C * OpaquePricing.Dominance.Supplement.harmonic (N - 1)) / (1 + C)) := by
  classical
  intro h
  let x : Fin 4 → ℝ := ![0, 1 / 3, 1 / 6, 1 / 2]
  let f : Fin 4 → ℝ := fun i => ((i.val : ℝ) + 1) *
    ∑ k : Fin 4, if i ≤ k then x k else 0
  have hf : ∀ i, f i ≤ 2 := by
    intro i
    fin_cases i <;> norm_num [f, x, Fin.sum_univ_succ, Fin.le_def, -Fin.val_fin_le]
  have hf1 : f (1 : Fin 4) = 2 := by
    norm_num [f, x, Fin.sum_univ_succ, Fin.le_def, -Fin.val_fin_le]
  have hM : weightedTailMax x = 2 := by
    change (Finset.univ.image f ∪ {0}).max' (by simp) = 2
    apply le_antisymm
    · apply Finset.max'_le
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact hf i
      · have ha0 : a = 0 := Finset.mem_singleton.mp ha
        norm_num [ha0]
    · apply Finset.le_max'
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(1 : Fin 4), Finset.mem_univ _, hf1⟩)
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    fin_cases i <;> norm_num [x]
  have hsum : ∑ i, x i ≤ 1 := by norm_num [x, Fin.sum_univ_succ, Fin.le_def, -Fin.val_fin_le]
  have hbad := h (N := 5) (by decide) x hx hsum (1 / 24) (by norm_num)
  norm_num [hM, x, OpaquePricing.Dominance.Supplement.harmonic, Fin.sum_univ_succ, Fin.le_def, -Fin.val_fin_le] at hbad

#check solution
#print axioms solution
