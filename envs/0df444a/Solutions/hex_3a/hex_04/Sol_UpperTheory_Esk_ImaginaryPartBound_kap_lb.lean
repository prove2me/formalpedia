-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.kap_lb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:16:03.04432+00:00
-- url     : https://prove2.me/submissions/0382ba2a-c458-42ec-88d1-de634bcc9e1f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (C c U : ℝ) (hc : 0 < c) (z w : P) (hz : |z.1.re| ≤ C ∧ c ≤ |z.1.im| ∧ |z.1.im| ≤ U)
    (hw : |w.1.re| ≤ C ∧ c ≤ |w.1.im| ∧ |w.1.im| ≤ U) (hzw : 0 < z.1.im * w.1.im) :
    c ^ 2 / (C ^ 2 + U ^ 2) ≤ kap z w := by
  obtain ⟨hzr, hzi1, hzi2⟩ := hz
  obtain ⟨hwr, hwi1, hwi2⟩ := hw
  unfold kap
  rw [if_pos hzw]
  have hnorm : ‖z.1 - conj w.1‖ ^ 2 = (z.1.re - w.1.re) ^ 2 + (z.1.im + w.1.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hnorm]
  have habs : z.1.im * w.1.im = |z.1.im| * |w.1.im| := by rw [← abs_mul, abs_of_pos hzw]
  have hp : c ^ 2 ≤ z.1.im * w.1.im := by
    rw [habs]; nlinarith [mul_le_mul hzi1 hwi1 hc.le (abs_nonneg _)]
  have hU0 : 0 ≤ U := le_trans (abs_nonneg _) hzi2
  have hU : 0 < U := by linarith
  have hzr' := abs_le.mp hzr
  have hwr' := abs_le.mp hwr
  have hre : (z.1.re - w.1.re) ^ 2 ≤ 4 * C ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * C - (z.1.re - w.1.re))
      (by linarith : (0:ℝ) ≤ 2 * C + (z.1.re - w.1.re))]
  have him2 : (z.1.im + w.1.im) ^ 2 ≤ 4 * U ^ 2 := by
    nlinarith [sq_abs z.1.im, sq_abs w.1.im, mul_le_mul hzi2 hzi2 (abs_nonneg _) hU0,
      mul_le_mul hwi2 hwi2 (abs_nonneg _) hU0, mul_le_mul hzi2 hwi2 (abs_nonneg _) hU0]
  have hden : 0 < (z.1.re - w.1.re) ^ 2 + (z.1.im + w.1.im) ^ 2 := by
    nlinarith [sq_nonneg (z.1.re - w.1.re), sq_nonneg z.1.im, sq_nonneg w.1.im]
  have hCU : 0 < C ^ 2 + U ^ 2 := by positivity
  rw [div_le_div_iff₀ hCU hden]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hre him2) (sq_nonneg c),
    mul_le_mul_of_nonneg_right hp hCU.le]
end UpperTheory.Esk.ImaginaryPartBound
