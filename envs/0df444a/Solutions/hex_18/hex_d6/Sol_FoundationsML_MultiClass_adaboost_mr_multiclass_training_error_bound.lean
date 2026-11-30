-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_multiclass_training_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:49:04.206623+00:00
-- url     : https://prove2.me/submissions/aedaee9b-8a71-4dba-bade-df95e098b90d

import Theorems.hex_7a.hex_3a.Thm_FoundationsML_MultiClass_adaboost_mr_pairwise_error_bound

open FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    (1 / (m : ℝ)) * ∑ i, (if ∃ l, l ≠ y i ∧
        MREnsemble S y h T (S i, y i) ≤ MREnsemble S y h T (S i, l) then (1 : ℝ) else 0) ≤
      k * Real.exp (-2 * ∑ t ∈ Finset.range T,
        ((MREpsPlus S y h t - MREpsMinus S y h t) / 2) ^ 2) := by
  set f := MREnsemble S y h T
  have hpair := adaboost_mr_pairwise_error_bound hm hk S y T h hh hne
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpt : ∀ i, (if ∃ l, l ≠ y i ∧ f (S i, y i) ≤ f (S i, l) then (1 : ℝ) else 0) ≤
      ∑ j : Fin k, (if f (S i, y i) - f (S i, (y i).succAbove j) ≤ 0 then (1 : ℝ) else 0) := by
    intro i
    split_ifs with hex
    · obtain ⟨l, hl, hle⟩ := hex
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
      calc (1 : ℝ) = (if f (S i, y i) - f (S i, (y i).succAbove j) ≤ 0 then (1 : ℝ) else 0) := by
            rw [if_pos (by linarith)]
        _ ≤ _ := Finset.single_le_sum (f := fun j => if f (S i, y i) -
              f (S i, (y i).succAbove j) ≤ 0 then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hsum : ∑ i, (if ∃ l, l ≠ y i ∧ f (S i, y i) ≤ f (S i, l) then (1 : ℝ) else 0) ≤
      ∑ p : Fin m × Fin k, (if f (S p.1, y p.1) - f (S p.1, (y p.1).succAbove p.2) ≤ 0
        then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => hpt i
  unfold MRPairError at hpair
  have : (1 / (m : ℝ)) * ∑ i, (if ∃ l, l ≠ y i ∧ f (S i, y i) ≤ f (S i, l) then (1 : ℝ) else 0) ≤
      k * ((1 / ((m : ℝ) * k)) * ∑ p : Fin m × Fin k,
        (if f (S p.1, y p.1) - f (S p.1, (y p.1).succAbove p.2) ≤ 0 then (1 : ℝ) else 0)) := by
    set P := ∑ p : Fin m × Fin k,
        (if f (S p.1, y p.1) - f (S p.1, (y p.1).succAbove p.2) ≤ 0 then (1 : ℝ) else 0)
    rw [show (k : ℝ) * ((1 / ((m : ℝ) * k)) * P) = (1 / (m : ℝ)) * P by field_simp]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  exact this.trans (mul_le_mul_of_nonneg_left hpair hk'.le)
