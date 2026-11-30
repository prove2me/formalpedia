-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitKernelAverageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:01:41.580242+00:00
-- url     : https://prove2.me/submissions/7cb3a4ed-8a3e-4660-8ce1-0242b793c015

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_21.hex_0a.Thm_Kyprianou_Ch05_uniformSplitAverageBoundedContinuousV1
import Theorems.hex_6c.hex_f5.Thm_Kyprianou_Ch05_uniformSplitScalingV1
import Theorems.hex_ff.hex_7a.Thm_Kyprianou_Ch05_uniformSplitTriangleFubiniV1
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Uniform averaging leaves the integrated passage kernel unchanged. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ y in Ici (0 : Real), ∫ v in Ioi y,
        (∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) ∂Pi ∂volume := by
  let g : Real → Real := fun v =>
    ∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume
  obtain ⟨hg,hb⟩ := uniformSplitAverageBoundedContinuousV1 f hf
  let F : Real × Real → Real := fun p => g (p.1+p.2)
  have hF : IsBoundedContinuousTest F := by
    refine ⟨hg.comp (continuous_fst.add continuous_snd), ?_⟩
    obtain ⟨M,hM,hM'⟩ := hb
    exact ⟨M,hM,fun p => hM' (p.1+p.2)⟩
  change _ = ∫ y in Ici (0 : Real), ∫ v in Ioi y, g v ∂Pi ∂volume
  have hK := uniformSplitTriangleFubiniV1 Pi hMoment F hF
  simp only [F, sub_add_cancel] at hK
  rw [uniformSplitTriangleFubiniV1 Pi hMoment f hf, hK]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : 0 < v
  · have h := uniformSplitScalingV1 f v hv
    change g v = _ at h
    rw [integral_Icc_eq_integral_Ico] at h
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ico,
      sub_zero, ENNReal.toReal_ofReal hv.le, smul_eq_mul, h]
    field_simp
  · simp [Ico_eq_empty_of_le (le_of_not_gt hv)]
