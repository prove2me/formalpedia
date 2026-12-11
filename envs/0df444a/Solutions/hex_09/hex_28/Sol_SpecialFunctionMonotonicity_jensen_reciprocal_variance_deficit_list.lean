-- Prove2me | solution 1 for SpecialFunctionMonotonicity.jensen_reciprocal_variance_deficit_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:03:07.661353+00:00
-- url     : https://prove2.me/submissions/3f23b1d9-163d-483b-b7e9-31f4d5a6be08

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
import Theorems.hex_a4.hex_ce.Thm_SpecialFunctionMonotonicity_recip_linear_tangent_list
import Theorems.hex_0d.hex_2c.Thm_SpecialFunctionMonotonicity_varDeficitSum_nonneg

open SpecialFunctionMonotonicity

theorem solution
    (D uBar : Int) (hD : 0 < D) (huBar : 0 ≤ uBar)
    (pts : List (Int × Int))
    (hpts : ∀ x ∈ pts, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (hmean : sumPU pts = sumP pts * uBar) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) - sumP pts * D * R.2) * ((D + uBar) * V.2)
      = V.1 * ((D + uBar) ^ 2 * R.2) ∧
    0 ≤ V.1 ∧ 0 < V.2 := by
  have hlin := recip_linear_tangent_list D uBar pts
  have hv := varDeficitSum_nonneg D uBar hD huBar pts hpts
  dsimp only at hlin ⊢
  rw [hmean] at hlin
  exact ⟨by grind, hv.1, hv.2⟩
