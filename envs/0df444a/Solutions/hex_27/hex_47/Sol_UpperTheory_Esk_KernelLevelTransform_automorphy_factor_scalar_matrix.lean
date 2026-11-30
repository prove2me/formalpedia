-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.automorphy_factor_scalar_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:17:39.218851+00:00
-- url     : https://prove2.me/submissions/d17e496d-eedc-45a5-b3db-ea39231f352d

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (k : ℕ) (g : GL (Fin 2) ℝ) (h10 : g 1 0 = 0) (h01 : g 0 1 = 0) (h : g 0 0 = g 1 1) (z : P) :
    j1 k g z = ((SignType.sign (g 0 0) : ℝ) : ℂ) ^ k := by
  have hdet : g.val.det = g 0 0 * g 0 0 := by rw [det_eq, h01, ← h]; ring
  have ha : g 0 0 ≠ 0 := by
    intro h0
    apply g.det_ne_zero
    rw [hdet, h0, zero_mul]
  unfold j1 den
  rw [h10, ← h, hdet]
  have hr : (g 0 0) ^ k * |g 0 0 * g 0 0| ^ (-(k : ℝ) / 2) = (SignType.sign (g 0 0) : ℝ) ^ k := by
    have e1 : |g 0 0 * g 0 0| ^ (-(k : ℝ) / 2) = (|g 0 0| ^ k)⁻¹ := by
      rw [abs_mul, ← sq, ← Real.rpow_natCast_mul (abs_nonneg _), show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
        Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]
    rw [e1]
    have hb : |g 0 0| ^ k ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 ha)
    field_simp
    conv_lhs => rw [← sign_mul_abs (g 0 0)]
    rw [mul_pow]
    ring
  have := congrArg (fun r : ℝ => (r : ℂ)) hr
  push_cast at this ⊢
  simpa using this
end UpperTheory.Esk.KernelLevelTransform
