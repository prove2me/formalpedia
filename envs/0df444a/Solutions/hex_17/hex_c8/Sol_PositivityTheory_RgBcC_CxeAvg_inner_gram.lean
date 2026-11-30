-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.inner_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:52:47.000786+00:00
-- url     : https://prove2.me/submissions/5c7a3cd8-99a2-498c-8be4-903303edd7df

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Theorems.hex_45.hex_7b.Thm_PositivityTheory_RgBcC_CxeAvg_gramQ_def
import Theorems.hex_2d.hex_cd.Thm_PositivityTheory_RgBcC_CxeAvg_Fk_int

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
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) (v : EV n lam) :
    ⟪v, gramQ lam v⟫_ℂ = ((∫ k, ‖Ak lam k v‖ ^ 2 ∂(Measure.haar : Measure (UK n)) : ℝ) : ℂ) := by
  rw [gramQ_def, ContinuousLinearMap.integral_apply (Fk_int hF lam),
    ← integral_inner ((Fk_int hF lam).apply_continuousLinearMap v), ← integral_complex_ofReal]
  congr 1
  funext k
  rw [Fk, ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl
end PositivityTheory.RgBcC.CxeAvg
