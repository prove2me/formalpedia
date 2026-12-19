-- Prove2me | solution 1 for ProperEqExtensive.Sec21.pure_one_action
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:09.714448+00:00
-- url     : https://prove2.me/submissions/09d1d11c-ccc1-452e-8c41-8c94efc3671c

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem pure_one_action' (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (j : Fin T.k) :
    (s (T.parent j) = 1 → ∃! a, a ∈ T.acts j ∧ s a = 1) ∧
      (s (T.parent j) = 0 → ∀ a ∈ T.acts j, s a = 0) := by
  simp only [TFDP.pure, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  obtain ⟨c, hX, rfl⟩ := hs
  have h01 : ∀ σ, T.toReal c σ = 0 ∨ T.toReal c σ = 1 := fun σ => by
    unfold TFDP.toReal; split_ifs <;> simp
  have hnn : ∀ σ, 0 ≤ T.toReal c σ := hX.2.2
  have hflow := hX.2.1 j
  refine ⟨fun h1 => ?_, fun h0 a ha => ?_⟩
  · rw [h1] at hflow
    obtain ⟨a, ha, hapos⟩ : ∃ a ∈ T.acts j, 0 < T.toReal c a := by
      by_contra hcon
      push Not at hcon
      have : ∑ σ ∈ T.acts j, T.toReal c σ ≤ 0 :=
        Finset.sum_nonpos fun σ hσ => hcon σ hσ
      linarith
    have ha1 : T.toReal c a = 1 := by
      rcases h01 a with h | h
      · linarith
      · exact h
    refine ⟨a, ⟨ha, ha1⟩, fun a' ⟨ha', ha'1⟩ => ?_⟩
    by_contra hne
    have hsub : ({a, a'} : Finset (Fin T.m)) ⊆ T.acts j := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair (Ne.symm hne), ha1, ha'1] at this
    linarith
  · rw [h0] at hflow
    have hle : T.toReal c a ≤ ∑ σ ∈ T.acts j, T.toReal c σ :=
      Finset.single_le_sum (fun σ _ => hnn σ) ha
    linarith [hnn a]

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (j : Fin T.k) :
    (s (T.parent j) = 1 → ∃! a, a ∈ T.acts j ∧ s a = 1) ∧
      (s (T.parent j) = 0 → ∀ a ∈ T.acts j, s a = 0) :=
  ProperEqExtensive.Sec21.pure_one_action' T s hs j
