-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_grid_corrected_value_cost
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:45:44.725194+00:00
-- url     : https://prove2.me/submissions/9ae1e9ea-c067-4a94-ad3f-54664732d204

import Mathlib
import Theorems.hex_70.hex_22.Thm_AvramDividend_Classical_avram_locmoll_band_grid_terminal_telescope
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (g : ℝ → ℝ)
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ) :
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    (∑ i ∈ Finset.range N, if v i < v (i+1) then E (v (i+1)) * (g (Z i) - g (B (v (i+1)))) else 0) =
      (∑ i ∈ Finset.range N, E (v (i+1)) * (g (Z i) - g (Y (v (i+1))))) -
        (if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then 0 else
          E θ * (g (riskProcess X x D θ ω) - g (Y θ))) := by 
  classical
  dsimp only
  by_cases hp : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
  · rw [if_pos hp,sub_zero]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hlt : v i < v (i+1)
    · rw [if_pos hlt]
      have hb : ¬ (v (i+1) = θ ∧ ¬ (v (i+1) = 0 ∨ (v (i+1) : ℝ≥0∞) < ruinTime X x D ω)) :=
        fun h => h.2 (h.1.symm ▸ hp)
      rw [if_neg hb]
    · have he := le_antisymm (hv (Nat.le_succ i)) (le_of_not_gt hlt)
      rw [if_neg hlt,he,sub_self,mul_zero]
  · rw [if_neg hp]
    have ht : 0 < θ := pos_iff_ne_zero.mpr (fun h => hp (Or.inl h))
    let z := Real.exp (-(q * (θ : ℝ))) *
      (g (riskProcess X x D θ ω) - g (x + X.X θ ω - rightLimit D θ ω))
    have htel := avram_locmoll_band_grid_terminal_telescope v N θ hv h0 hN ht z
    dsimp only [z] at htel
    rw [← htel,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hlt : v i < v (i+1)
    · rw [if_pos hlt]
      by_cases he : v (i+1) = θ
      · rw [if_pos ⟨he,fun h => hp (he ▸ h)⟩, if_pos ⟨hlt,he⟩]
        simp only [z,he]
        ring
      · rw [if_neg (fun h => he h.1),if_neg (fun h => he h.2),sub_zero]
    · have he := le_antisymm (hv (Nat.le_succ i)) (le_of_not_gt hlt)
      rw [if_neg hlt,if_neg (fun h => hlt h.1),he,sub_self,mul_zero,sub_zero]
