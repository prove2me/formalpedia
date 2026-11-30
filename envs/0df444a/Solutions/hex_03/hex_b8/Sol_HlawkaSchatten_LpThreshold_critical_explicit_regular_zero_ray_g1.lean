-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:05:25.720151+00:00
-- url     : https://prove2.me/submissions/bc87dd3e-8551-4299-938e-2829867c40a8

import Theorems.hex_14.hex_38.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g1_packKeep75_0
import Theorems.hex_8e.hex_7b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g1_packKeep75_1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(137/1200:ℚ), (499/1200:ℚ), (47/100:ℚ), (0:ℚ)], ![(4521/40000:ℚ), (16467/40000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(2714047357591/6144000000000:ℚ), (158976866587051/384000000000000:ℚ), (110790347127023/768000000000000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(44224507480499/96000000000000:ℚ), (60636422302211/153600000000000:ℚ), (111021828644953/768000000000000:ℚ)], ![(47/100:ℚ), (499/1200:ℚ), (137/1200:ℚ)], ![(11084056014343/24000000000000:ℚ), (39884868413377/96000000000000:ℚ), (11778907529251/96000000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with cut | cut
  · rcases le_total x ((-1/2:ℚ):ℝ) with cut0 | cut0
    · rcases le_total y ((0:ℚ):ℝ) with cut00 | cut00
      · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inl (⟨⟨hx0,cut0⟩,⟨hy0,cut00⟩⟩))
      · rcases le_total y ((1/2:ℚ):ℝ) with cut001 | cut001
        · rcases le_total y ((1/4:ℚ):ℝ) with cut0010 | cut0010
          · rcases le_total x ((-3/4:ℚ):ℝ) with cut00100 | cut00100
            · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_0 x y (Or.inr (Or.inr (⟨⟨hx0,cut00100⟩,⟨cut00,cut0010⟩⟩)))
            · rcases le_total y ((1/8:ℚ):ℝ) with cut001001 | cut001001
              · rcases le_total x ((-5/8:ℚ):ℝ) with cut0010010 | cut0010010
                · rcases le_total y ((1/16:ℚ):ℝ) with cut00100100 | cut00100100
                  · rcases le_total x ((-11/16:ℚ):ℝ) with cut001001000 | cut001001000
                    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_0 x y (Or.inl (⟨⟨cut00100,cut001001000⟩,⟨cut00,cut00100100⟩⟩))
                    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_0 x y (Or.inr (Or.inl (⟨⟨cut001001000,cut0010010⟩,⟨cut00,cut00100100⟩⟩)))
                  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut00100,cut0010010⟩,⟨cut00100100,cut001001⟩⟩))))))
                · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inl (⟨⟨cut0010010,cut0⟩,⟨cut00,cut001001⟩⟩))))
              · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨cut00100,cut0⟩,⟨cut001001,cut0010⟩⟩)))))
          · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨hx0,cut0⟩,⟨cut0010,cut001⟩⟩))))))))
        · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨hx0,cut0⟩,⟨cut001,hy1⟩⟩)))))))
    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inl (⟨⟨cut0,cut⟩,⟨hy0,hy1⟩⟩)))
  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g1_packKeep75_1 x y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨⟨cut,hx1⟩,⟨hy0,hy1⟩⟩))))))))

#print axioms solution
