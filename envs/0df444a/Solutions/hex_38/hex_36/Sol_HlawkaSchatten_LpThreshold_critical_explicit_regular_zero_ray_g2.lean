-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:05:27.518563+00:00
-- url     : https://prove2.me/submissions/86bc2ecb-bcae-4962-8750-d933806665ef

import Theorems.hex_3b.hex_5b.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g2_r11
import Theorems.hex_d0.hex_18.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g2_packKeep75_1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)], ![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)], ![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with cut | cut
  · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2_packKeep75_1 x y (Or.inr (⟨⟨hx0,cut⟩,⟨hy0,hy1⟩⟩))
  · rcases le_total y ((0:ℚ):ℝ) with cut1 | cut1
    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2_packKeep75_1 x y (Or.inl (⟨⟨cut,hx1⟩,⟨hy0,cut1⟩⟩))
    · exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2_r11 x y ⟨cut,hx1⟩ ⟨cut1,hy1⟩

#print axioms solution
