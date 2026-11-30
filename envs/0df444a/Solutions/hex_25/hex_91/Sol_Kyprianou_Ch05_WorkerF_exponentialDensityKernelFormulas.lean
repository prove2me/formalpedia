-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.exponentialDensityKernelFormulas
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:01.018075+00:00
-- url     : https://prove2.me/submissions/dd6ea9e3-8d2e-43b8-b073-d9ba84f9a5b2

import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_e7.hex_5d.Thm_Kyprianou_Ch05_WorkerF_kernelWeightPointwise
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Evaluate the exponential density tail and its Laplace transform using the positive exponential integral and the pointwise combined rate identity. -/
theorem solution
    (a : ℝ) (ha : 0 < a) :
    (∀ u : ℝ, (∫⁻ v in Ioi u, ENNReal.ofReal (a*Real.exp (-a*v))) =
      ENNReal.ofReal (Real.exp (-a*u))) ∧
    (∀ b : ℝ, 0 ≤ b →
      (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (a*Real.exp (-a*v)) *
        ENNReal.ofReal (Real.exp (-b*v))) = ENNReal.ofReal (a/(a+b))) := by
  have ht (c u : ℝ) (hc : 0 < c) :
      (∫⁻ v in Ioi u, ENNReal.ofReal (c*Real.exp (-c*v))) =
        ENNReal.ofReal (Real.exp (-c*u)) := by
    simp_rw [ENNReal.ofReal_mul hc.le]
    rw [lintegral_const_mul _ (by fun_prop),
      AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi c u hc,
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    field_simp [ne_of_gt hc]
  refine ⟨fun u => ht a u ha, ?_⟩
  intro b hb
  have hab : 0 < a+b := add_pos_of_pos_of_nonneg ha hb
  simp_rw [Kyprianou.Ch05.WorkerF.kernelWeightPointwise a b _ ha hb]
  rw [lintegral_const_mul _ (by fun_prop), ht (a+b) 0 hab]
  simp
