-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_7_iv_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:02:38.051147+00:00
-- url     : https://prove2.me/submissions/2f27d917-e4a0-445d-9d79-0462fd7acaff

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Theorems.hex_ab.hex_fc.Thm_Kyprianou_Ch08_StageB_sourceCriticalEsscherSlope
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_0d.hex_a5.Thm_Kyprianou_Ch08_StageB_positiveLevelOneDiscountFromTwo
import Theorems.hex_b9.hex_f2.Thm_Kyprianou_Ch08_StageB_bvOriginPointReturnSource
import Theorems.hex_d8.hex_5b.Thm_Kyprianou_Ch08_StageB_exercise8_7_iv_unboundedOriginPointReturn
import Theorems.hex_8e.hex_f0.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_ii_v2
import Theorems.hex_82.hex_64.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_iii_v2
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact assembly of Exercise 8.7(iv) from the two preceding numbered parts. -/
theorem solution : exercise8_7_iv_v3 := by
  have hii : exercise8_7_ii := part_exercise8_7_ii_v2
  have hiii : exercise8_7_iii := part_exercise8_7_iii_v2
  intro Ω _ P _ D ψ W hψ hW p hp
  let c := Phi ψ p
  have hRoot := ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 p hp).1.2.1
  change 0 ≤ c ∧ ψ c = p at hRoot
  obtain ⟨hSlope, _, hCrit⟩ := sourceCriticalEsscherSlope Ω P D ψ hψ p hp
  refine ⟨hSlope,?_,?_,?_⟩
  · intro x hx
    have h2 := hiii Ω P D ψ hψ p 0 x hp le_rfl hx
    have h1 := positiveLevelOneDiscountFromTwo Ω P D ψ hψ p x hx h2
    have hTilt := (hii Ω P D ψ W hψ hW x c p hx hRoot.1 hp).1
    have hCrit' : esscherDownCoefficient ψ c p = selectedRightSlope ψ c := hCrit
    rw [h1,hTilt]
    change Real.exp (c*x) * (Zscale (p-ψ c) (tiltedScale c (W p)) x -
      esscherDownCoefficient ψ c p * tiltedScale c (W p) x) =
      Real.exp (c*x) - selectedRightSlope ψ c * W p x
    rw [hRoot.2,sub_self,hCrit']
    simp only [Zscale,zero_mul,add_zero,tiltedScale,mul_sub,mul_one]
    have hE : Real.exp (c*x)*Real.exp (-c*x) = 1 := by
      rw [← Real.exp_add]
      simp [show c*x+(-c)*x=0 by ring]
    calc
      _ = Real.exp (c*x) - selectedRightSlope ψ c *
          (Real.exp (c*x)*Real.exp (-c*x)) * W p x := by ring
      _ = _ := by rw [hE,mul_one]
  · intro hBV
    exact bvOriginPointReturnSource Ω P D ψ W hψ hW p hp hBV
  · intro hUBV
    exact (exercise8_7_iv_unboundedOriginPointReturn Ω P D hUBV).2 p
