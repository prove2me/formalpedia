-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g5_packKeep75_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:36.234789+00:00
-- url     : https://prove2.me/submissions/ef09294e-e7a9-4a85-bd33-cadb317c12ee

import Theorems.hex_49.hex_58.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ,
      (((((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/120:ℚ), (63/160:ℚ), (43/96:ℚ), (0:ℚ)], ![(627/4000:ℚ), (6237/16000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (499/1200:ℚ), (43/96:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (16467/40000:ℚ), (1419/3200:ℚ), (1/100:ℚ)], ![(19/120:ℚ), (229/600:ℚ), (23/50:ℚ), (0:ℚ)], ![(627/4000:ℚ), (7557/20000:ℚ), (2277/5000:ℚ), (1/100:ℚ)], ![(89/600:ℚ), (229/600:ℚ), (47/100:ℚ), (0:ℚ)], ![(2937/20000:ℚ), (7557/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(109/800:ℚ), (63/160:ℚ), (47/100:ℚ), (0:ℚ)], ![(10791/80000:ℚ), (6237/16000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(43/96:ℚ), (63/160:ℚ), (19/120:ℚ)], ![(73948737/167772160:ℚ), (3301212361/8388608000:ℚ), (1389958789/8388608000:ℚ)], ![(43/96:ℚ), (499/1200:ℚ), (109/800:ℚ)], ![(738950763/1677721600:ℚ), (17432276017/41943040000:ℚ), (1509248727/10485760000:ℚ)], ![(23/50:ℚ), (229/600:ℚ), (19/120:ℚ)], ![(9480067233/20971520000:ℚ), (16029059239/41943040000:ℚ), (1390769259/8388608000:ℚ)], ![(47/100:ℚ), (229/600:ℚ), (89/600:ℚ)], ![(19390934787/41943040000:ℚ), (16017019989/41943040000:ℚ), (816885653/5242880000:ℚ)], ![(47/100:ℚ), (63/160:ℚ), (109/800:ℚ)], ![(19352825737/41943040000:ℚ), (3309807871/8388608000:ℚ), (1510293727/10485760000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y region
  apply HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g5 x y <;> rcases region with ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ | ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ <;> apply abs_le.mpr <;> constructor <;> norm_num at * <;> linarith
