-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_1_r0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:06.40787+00:00
-- url     : https://prove2.me/submissions/8eb5d696-577c-488c-a7c0-3c60704ec0a5

import Theorems.hex_93.hex_12.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) → (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(42842083/500000000:ℚ), (14043903/31250000:ℚ), (232455469/500000000:ℚ)], ![(85927197/1000000000:ℚ), (446790231/1000000000:ℚ), (116820643/250000000:ℚ)], ![(18158233/250000000:ℚ), (460939829/1000000000:ℚ), (466427239/1000000000:ℚ)], ![(59765143/1000000000:ℚ), (18854153/40000000:ℚ), (58610129/125000000:ℚ)], ![(59823647/1000000000:ℚ), (471973951/1000000000:ℚ), (234101201/500000000:ℚ)], ![(26494981/500000000:ℚ), (118871339/250000000:ℚ), (235762341/500000000:ℚ)], ![(72637531/1000000000:ℚ), (226899683/500000000:ℚ), (473563103/1000000000:ℚ)], ![(65887331/1000000000:ℚ), (455527233/1000000000:ℚ), (119646359/250000000:ℚ)], ![(66042739/1000000000:ℚ), (451590643/1000000000:ℚ), (241183309/500000000:ℚ)], ![(13248541/250000000:ℚ), (461561989/1000000000:ℚ), (485443847/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_1 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
