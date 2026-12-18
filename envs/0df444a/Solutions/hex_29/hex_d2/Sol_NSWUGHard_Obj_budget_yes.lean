-- Prove2me | solution 1 for NSWUGHard.Obj.budget_yes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:50.098092+00:00
-- url     : https://prove2.me/submissions/be1b47e4-91e2-4388-a65a-54ae4ebb0d33

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

open NSWUGHard NSWUGHard.Family2Instance

theorem solution (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2YesProp ε I) :
    ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      3 * (1 - (ε : ℝ)) ≤
        budgetedWelfare I.inst.realVal (fun _ => 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ)) X := by
  obtain ⟨hF, X, _hcard, hX⟩ := h
  obtain ⟨hn, hnn, -, -, -, -⟩ := hF
  refine ⟨X, ?_⟩
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hnR : (0 : ℝ) < I.inst.n := by exact_mod_cast hn
  set b : ℝ := 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ) with hb
  have key : ∀ u, b ≤ bundleValue I.inst.realVal X u := by
    intro u
    by_cases hu : u ∈ valuedLargeRecipients ε I X
    · simp only [valuedLargeRecipients, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨g, hg, -, hval⟩ := hu
      have hle : (I.inst.realVal u g) ≤ bundleValue I.inst.realVal X u := by
        unfold bundleValue
        refine le_trans ?_ (Finset.single_le_sum (fun g' _ => ?_) (Finset.mem_univ g))
        · simp only [hg, if_true]; exact le_refl _
        · split_ifs
          · show (0:ℝ) ≤ ((I.inst.val u g' : ℚ) : ℝ); exact_mod_cast hnn u g'
          · exact le_refl 0
      have hv : I.inst.realVal u g = 1 / (ε : ℝ) := by
        simp [AddInstance.realVal, hval]
      rw [hv] at hle
      refine le_trans ?_ hle
      rw [hb, div_le_div_iff₀ hnR hε0']
      have h1 : (1 : ℝ) ≤ I.inst.n := by exact_mod_cast hn
      nlinarith [sq_nonneg ((ε:ℝ) - 1/2)]
    · have := hX u hu
      rw [hb]
      calc 3 * (1 - (ε:ℝ)) / (I.inst.n : ℝ) = 3 / (I.inst.n : ℝ) * (1 - ε) := by ring
        _ ≤ _ := this
  unfold budgetedWelfare
  have : ∑ i : Fin I.inst.n, min (bundleValue I.inst.realVal X i) b = ∑ _i : Fin I.inst.n, b :=
    Finset.sum_congr rfl (fun i _ => min_eq_right (key i))
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hb]
  field_simp
  rfl
