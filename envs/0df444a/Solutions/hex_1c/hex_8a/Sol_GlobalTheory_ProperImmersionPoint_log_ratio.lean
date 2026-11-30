-- Prove2me | solution 1 for GlobalTheory.ProperImmersionPoint.log_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T06:05:08.311695+00:00
-- url     : https://prove2.me/submissions/035b5837-1c41-4909-aa38-03fd7d40424d

import Mathlib
import Definitions.hex_87.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpolationModelInequalities
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_ae.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSelectForms
import Definitions.hex_e3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CptDifferentiable
import Theorems.hex_07.hex_d6.Thm_GlobalTheory_ProperImmersionPoint_pnorm_sq
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_ProperImmersionPoint_phla_lin
import Theorems.hex_52.hex_cd.Thm_GlobalTheory_ProperImmersionPoint_sum_pnorm_sq
import Theorems.hex_d0.hex_9a.Thm_GlobalTheory_ProperImmersionPoint_sum_norm_pos
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ProperImmersionPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ProperImmersionPoint
theorem _root_.solution {r : ℕ} {X : Data E r} {L eW : Wt X.Ψ r} {N a : ℕ}
    {w : Fin N → Frame X.Ψ r → ℂ} {et : Frame X.Ψ r → ℂ}
    (hnz : ∀ x ∈ X.dom, ∃ k, w k x ≠ 0) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
    (h : et x ≠ 0) : Real.log (ratio X L eW a w et x) =
      Real.log (Complex.normSq (et x)) + phla X (a • L - eW) x +
        (-(a : ℝ)) * Real.log (∑ k, ‖w k x‖ ^ 2) := by
  have hA : 0 < ‖et x‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2
  have hW := sum_norm_pos hnz hx
  unfold ratio
  rw [phla_lin X hx, pnorm_sq X _ _ hx, sum_pnorm_sq L w hx,
    Real.log_div (mul_pos hA (Real.exp_pos _)).ne' (pow_pos (mul_pos hW (Real.exp_pos _)) _).ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow _ a,
    Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp, Complex.normSq_eq_norm_sq]
  ring
end GlobalTheory.ProperImmersionPoint
