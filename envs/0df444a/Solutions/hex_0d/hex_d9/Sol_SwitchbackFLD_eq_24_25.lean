-- Prove2me | solution 1 for SwitchbackFLD.eq_24_25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:49:01.865237+00:00
-- url     : https://prove2.me/submissions/8f2f7b56-c167-45bc-bde2-2d130088ef2a

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD

theorem solution (pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (hqsum : ∑ i, q i = 1)
    (P : Population) (ϵ δ : ℝ) (T : ℕ) (ι : ℕ → Fin 3) :
    estTotal3 pstar q P ϵ δ T ι =
        q 2 * (1 + q 2 / q 1) *
          ((Cagg (threeS pstar ϵ) q δ P T ι 1 - Cagg (threeS pstar ϵ) q δ P T ι 2) -
            (Cagg (threeS pstar ϵ) q δ P T ι 0 - Cagg (threeS pstar ϵ) q δ P T ι 1)) / ϵ ∧
      estTotal3 pstar q P ϵ δ T ι =
        q 2 * (1 + q 2 / q 1) *
          (2 * Cagg (threeS pstar ϵ) q δ P T ι 1 - Cagg (threeS pstar ϵ) q δ P T ι 0 -
            Cagg (threeS pstar ϵ) q δ P T ι 2) / ϵ  := by
  classical
  let C := totalSales (threeS pstar ϵ) q δ P ι
  let a := fun (i : Fin 3) => ∑ t ∈ Finset.Icc 1 T, C t * (if ι (t - 1) = i then (1 : ℝ) else 0)
  have split : ∑ t ∈ Finset.Icc 1 T, C t = a 0 + a 1 + a 2 := by
    dsimp only [a]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    generalize ι (t - 1) = j
    fin_cases j <;> norm_num <;> grind
  have hs : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hqsum
  have h0 := (hq 0).ne'
  have h1 := (hq 1).ne'
  have h2 := (hq 2).ne'
  let c := fun (i : Fin 3) => 1 / (q i * (T : ℝ)) * a i
  let e := 1 / ϵ * (((1 / (T : ℝ) * a 0 + (q 1 + q 2) / (T * q 1) * a 1) -
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, C t) - q 2 / q 1 *
      ((1 / (T * q 0) * a 0 - (1 / (T : ℝ) * a 0 + (q 1 + q 2) / (T * q 1) * a 1)) -
       ((1 / (T : ℝ) * a 0 + (q 1 + q 2) / (T * q 1) * a 1) - 1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, C t)))
  change e = q 2 * (1 + q 2 / q 1) * ((c 1 - c 2) - (c 0 - c 1)) / ϵ ∧
    e = q 2 * (1 + q 2 / q 1) * (2 * c 1 - c 0 - c 2) / ϵ
  suffices he : e = q 2 * (1 + q 2 / q 1) * ((c 1 - c 2) - (c 0 - c 1)) / ϵ by
    exact ⟨he, by rw [he]; ring⟩
  dsimp only [e, c]
  rw [split]
  by_cases ht : (T : ℝ) = 0
  · simp [ht]
  by_cases hε : ϵ = 0
  · simp [hε]
  field_simp
  grind
