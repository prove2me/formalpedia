-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.latin_square_parabola_low_n_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:28:16.976875+00:00
-- url     : https://prove2.me/submissions/4b91f85c-31ed-481a-b410-eec84bd0af40

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (g n : Int)
    (hg : g ≥ 2) (hn_lo : n ≥ g + 1) (hn_hi : n ≤ g * g - 3 * g + 2) :
    let v := n * n
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    2 * k * (mu - 2) + 4 * mu - lam * lam > 4 ∧
    parabolaMarginNum v k lam mu > 0 := by
  dsimp only [parabolaMarginNum]
  have hg4 : g ≥ 4 := by
    by_cases h2 : g = 2
    · subst h2; omega
    · by_cases h3 : g = 3
      · subst h3; omega
      · omega
  have hconc : (n - (g + 1)) * (g * g - 3 * g + 2 - n) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hlin :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) =
      (n - (g + 1)) * (g * g - 3 * g + 2 - n) +
      (2 * (g * g * g) - 5 * (g * g) + 4 * g - 3) * (n - (g + 1)) +
      (g * g * g * g + 2 * (g * g * g) - 6 * (g * g) - 1) := by
    grind
  have hgg : g * g ≥ 4 * g := by
    have : (g - 4) * g ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    have : (g - 4) * g = g * g - 4 * g := by grind
    omega
  have hggg : g * g * g ≥ 4 * (g * g) := by
    have : (g - 4) * (g * g) ≥ 0 := mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (by omega) (by omega))
    have : (g - 4) * (g * g) = g * g * g - 4 * (g * g) := by grind
    omega
  have hgggg : g * g * g * g ≥ 4 * (g * g * g) := by
    have : (g - 4) * (g * g * g) ≥ 0 :=
      mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega))
    have : (g - 4) * (g * g * g) = g * g * g * g - 4 * (g * g * g) := by grind
    omega
  have hslope : 2 * (g * g * g) - 5 * (g * g) + 4 * g - 3 > 0 := by omega
  have hterm2 : (2 * (g * g * g) - 5 * (g * g) + 4 * g - 3) * (n - (g + 1)) ≥ 0 :=
    mul_nonneg_of_nonneg (by omega) (by omega)
  have hgt4 :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) > 4 := by
    rw [hlin]; omega
  refine ⟨hgt4, ?_⟩
  have hnn_gt_mu : n * n > g * (g - 1) := by
    have h1 : (n - g) * (n + g) > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have h2 : (n - g) * (n + g) = n * n - g * g := by grind
    have h3 : g * (g - 1) = g * g - g := by grind
    omega
  have hvpos : n * n > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  have hdiff_pos :
      2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4 > 0 := by omega
  have hmul :
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4) > 0 :=
    mul_pos_of_pos_pos hvpos hdiff_pos
  have hre :
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2)) - 4) =
      n * n * (2 * (g * (n - 1)) * (g * (g - 1) - 2) + 4 * (g * (g - 1)) -
        ((n - 2) + (g - 1) * (g - 2)) * ((n - 2) + (g - 1) * (g - 2))) - 4 * (n * n) := by grind
  omega
