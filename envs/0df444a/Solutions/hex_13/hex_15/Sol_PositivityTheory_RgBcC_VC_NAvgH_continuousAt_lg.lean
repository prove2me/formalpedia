-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.NAvgH.continuousAt_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:07:15.459191+00:00
-- url     : https://prove2.me/submissions/d9962368-36be-48b7-b97b-5107aa1c8fe5

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_07.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_SecondCountableG
import Theorems.hex_3b.hex_81.Thm_P2M_PositivityTheory_RgBcC_VC_NAvgH_sq_nonneg__a709a7af78db
import Theorems.hex_a3.hex_f9.Thm_PositivityTheory_RgBcC_VC_NAvgH_lg_eq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Topology
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.NAvgH
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC.NAvgH
theorem _root_.solution (x : Mat n) (hx : x ∈ GLs n) : ContinuousAt lg x := by
  have hinv : ContinuousAt (fun y : Mat n => y⁻¹) x := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hx
  have hsq : Continuous (sq : Mat n → ℝ) := by
    unfold sq
    refine continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun b _ => ?_))
    exact (((continuous_apply b).comp (continuous_apply a)).norm).pow 2
  have hpos : 0 < 1 + sq x + sq x⁻¹ := by linarith [sq_nonneg' x, sq_nonneg' x⁻¹]
  rw [show (lg : Mat n → ℝ) = fun y => Real.log (1 + sq y + sq y⁻¹) from funext lg_eq]
  exact ((continuousAt_const.add hsq.continuousAt).add (hsq.continuousAt.comp hinv)).log hpos.ne'
end PositivityTheory.RgBcC.VC.NAvgH
