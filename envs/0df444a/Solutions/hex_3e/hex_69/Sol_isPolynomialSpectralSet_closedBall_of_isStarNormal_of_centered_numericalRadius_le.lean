-- Prove2me | solution 1 for isPolynomialSpectralSet_closedBall_of_isStarNormal_of_centered_numericalRadius_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:11:22.486513+00:00
-- url     : https://prove2.me/submissions/a99d0fdc-0587-4582-8db7-665555f32147

import Definitions.hex_d0.hex_86.Def_Operator_Crouzeix_NormalPolynomialBound
import Definitions.hex_9d.hex_cc.Def_Operator_Crouzeix_SpectralSetMonotone
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Definitions.hex_a4.hex_46.Def_Operator_Crouzeix_SpectralSetSuperset
import Theorems.hex_7c.hex_0d.Thm_isPolynomialSpectralSet_closedBall_centered_numericalRadius_of_isStarNormal
import Theorems.hex_97.hex_90.Thm_IsKPolynomialSpectralSet_mono_set
import Theorems.hex_76.hex_a5.Thm_IsPolynomialSpectralSet_mono_set


set_option autoImplicit false
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) [IsStarNormal A] (c : ℂ) {R : ℝ}
    (hR : numericalRadius (A - c • 1) ≤ R) :
    IsPolynomialSpectralSet A (Metric.closedBall c R) :=
  (isPolynomialSpectralSet_closedBall_centered_numericalRadius_of_isStarNormal
    A c).mono_set (Metric.closedBall_subset_closedBall hR)
      (isCompact_closedBall c R)
