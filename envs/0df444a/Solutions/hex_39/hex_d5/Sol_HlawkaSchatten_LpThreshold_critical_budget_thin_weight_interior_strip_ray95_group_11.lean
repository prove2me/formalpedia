-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T21:03:18.895204+00:00
-- url     : https://prove2.me/submissions/1f1b6a78-f7c9-4b2b-a2cf-547d338970c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_56.hex_b0.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_11_r0
import Theorems.hex_a7.hex_58.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_11_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (263/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (263/800:ℚ), (3/16:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (31/200:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (263/800:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (137/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(99303707/500000000:ℚ), (87393653/250000000:ℚ), (225908987/500000000:ℚ)], ![(12448563/62500000:ℚ), (336881191/1000000000:ℚ), (463941801/1000000000:ℚ)], ![(49017887/250000000:ℚ), (337873889/1000000000:ℚ), (466054563/1000000000:ℚ)], ![(22433021/125000000:ℚ), (74135027/200000000:ℚ), (449860697/1000000000:ℚ)], ![(20378961/125000000:ℚ), (3730897/10000000:ℚ), (115969653/250000000:ℚ)], ![(163471423/1000000000:ℚ), (184830371/500000000:ℚ), (93373567/200000000:ℚ)], ![(195999293/1000000000:ℚ), (334706083/1000000000:ℚ), (14665457/31250000:ℚ)], ![(79959969/500000000:ℚ), (370344211/1000000000:ℚ), (469735851/1000000000:ℚ)], ![(35908293/200000000:ℚ), (177374871/500000000:ℚ), (465708793/1000000000:ℚ)], ![(89814079/500000000:ℚ), (335091027/1000000000:ℚ), (97056163/200000000:ℚ)], ![(79918053/500000000:ℚ), (71006169/200000000:ℚ), (485133049/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_11_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_11_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution
