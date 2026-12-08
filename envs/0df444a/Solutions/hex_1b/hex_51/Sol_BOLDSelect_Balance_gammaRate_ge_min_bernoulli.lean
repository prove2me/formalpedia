-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_ge_min_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:17:36.959335+00:00
-- url     : https://prove2.me/submissions/6d28b338-62ba-42b0-b938-6576cfd8bb61

import Theorems.hex_28.hex_33.Thm_BOLDSelect_Balance_gammaRate_ge_min
import Theorems.hex_30.hex_3b.Thm_BOLDSelect_Balance_assumption1_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal c * (min (N n x) (N n y) : ℕ) ≤ gammaRate Fam (N n) (θ n) x y := by
  by_cases hxy : x = y
  · subst hxy
    exact absurd (tendsto_nhds_unique hθx hθy) hne
  classical
  set μ : Fin M → ℝ := fun z => if z = x then μx else μy with hμ
  have ex : μ x = μx := by simp [hμ]
  have ey : μ y = μy := by simp [hμ, Ne.symm hxy]
  set c := min μx μy / 2 with hc
  set d := (max μx μy + 1) / 2 with hd
  have hm0 : 0 < min μx μy := lt_min hμx.1 hμy.1
  have hM1 : max μx μy < 1 := max_lt hμx.2 hμy.2
  have hA1 := assumption1_bernoulli Fam hFam (fun _ => c) (fun _ => d)
    (fun _ => ⟨by rw [hc]; linarith, by rw [hd]; linarith⟩)
  have hmem : ∀ m, m ≤ max μx μy → min μx μy ≤ m → m ∈ Ioo c d := by
    intro m h1 h2
    constructor
    · rw [hc]; linarith
    · rw [hd]; linarith
  have h1 : μ x ∈ Ioo ((fun _ => c) x) ((fun _ => d) x) := by
    rw [ex]; exact hmem μx (le_max_left _ _) (min_le_left _ _)
  have h2 : μ y ∈ Ioo ((fun _ => c) y) ((fun _ => d) y) := by
    rw [ey]; exact hmem μy (le_max_right _ _) (min_le_right _ _)
  exact gammaRate_ge_min Fam μ (fun _ => c) (fun _ => d) hA1 N θ x y (by rw [ex, ey]; exact hne)
    h1 h2 (by rw [ex]; exact hθx) (by rw [ey]; exact hθy)


