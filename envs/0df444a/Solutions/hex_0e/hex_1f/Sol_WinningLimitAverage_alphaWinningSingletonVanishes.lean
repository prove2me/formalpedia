-- Prove2me | solution 1 for WinningLimitAverage.alphaWinningSingletonVanishes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:35:14.568521+00:00
-- url     : https://prove2.me/submissions/137e46f6-8b31-45b9-9e5e-02ccaa77bd33

import Mathlib
import Theorems.hex_6f.hex_6f.Thm_WinningLimitAverage_noCandidateTwoSupportersAgainstAll

namespace WinningLimitAverage
open Filter Topology

theorem icProb_mono {n m : ℕ} {E F : Profile n m → Prop} (h : ∀ P, E P → F P) :
    icProb n m E ≤ icProb n m F := by
  classical
  unfold icProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun P hP => by simp at hP ⊢; exact h P hP

theorem icProb_nonneg {n m : ℕ} (E : Profile n m → Prop) : 0 ≤ icProb n m E := by
  unfold icProb; positivity

theorem alphaWinningSingletonVanishes_aux (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ)
    (hn : 1 / α < n) :
    Tendsto (fun m : ℕ => winningProb α 1 n m) atTop (𝓝 0) := by
  have hαn : 1 < α * n := by
    rw [div_lt_iff₀ hα0] at hn; linarith
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hL := noCandidateTwoSupportersAgainstAll n hn0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL
    (fun m => icProb_nonneg _) (fun m => icProb_mono ?_)
  rintro P ⟨S, hS, hwin⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
  refine ⟨a, fun b hb => ?_⟩
  have h1 := hwin b (by simpa using hb)
  have h2 : committeePrefVoters P {a} b = prefVoters P a b := by
    unfold committeePrefVoters prefVoters; simp
  rw [h2] at h1
  have : (1 : ℝ) < (prefVoters P a b).card := lt_of_lt_of_le hαn h1
  exact_mod_cast this

end WinningLimitAverage

open WinningLimitAverage Filter Topology

theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ)
    (hn : 1 / α < n) :
    Tendsto (fun m : ℕ => winningProb α 1 n m) atTop (𝓝 0) :=
  alphaWinningSingletonVanishes_aux α hα0 hα1 n hn
