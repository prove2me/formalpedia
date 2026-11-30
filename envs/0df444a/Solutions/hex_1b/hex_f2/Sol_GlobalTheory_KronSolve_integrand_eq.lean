-- Prove2me | solution 1 for GlobalTheory.KronSolve.integrand_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:07:02.472184+00:00
-- url     : https://prove2.me/submissions/1a5107ac-6a7e-4dd5-8a7f-5deefbbba2db

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_2c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_WeightContDiffOn
import Theorems.hex_b2.hex_06.Thm_GlobalTheory_KronSolve_pnorm_sq
import Theorems.hex_7c.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_nonneg
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_a8.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_nsq_nonneg
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.KronSolve
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.KronSolve
theorem _root_.solution (X : Data E r) (la L : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ) (x0 : Frame X.Ψ r)
    (bb : ℝ) (s : Fin (nd X) → Frame X.Ψ r → ℂ) (A : ℝ) {z : V (nd X)} (hz : z ∈ OmF X x0) :
    densF X x0 z * (A * Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) / kaF X x0 bb z *
      (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (-(nd X : ℝ))) =
    A * Real.exp (-weight X la L ψ x0 bb z) *
      HE.nsq (fun k w => s k (cpt X x0 w)) z ^ (-(nd X : ℝ)) := by
  have hs : ∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2 =
      HE.nsq (fun k w => s k (cpt X x0 w)) z * Real.exp (-phla X L (cpt X x0 z)) := by
    unfold HE.nsq
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => pnorm_sq X L (s k) x0 hz
  rw [hs, Real.mul_rpow (HE.nsq_nonneg _ _) (Real.exp_pos _).le, ← Real.exp_mul]
  have hd : densF X x0 z = Real.exp (Real.log (densF X x0 z)) :=
    (Real.exp_log (OntoB.densF_pos hz)).symm
  have hw : Real.exp (-weight X la L ψ x0 bb z) =
      Real.exp (Real.log (densF X x0 z)) * Real.exp (-(phla X la (cpt X x0 z) + ψ (cpt X x0 z))) *
        Real.exp (-(-bb * rhF X x0 z)) * Real.exp (-phla X L (cpt X x0 z) * -(nd X : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold weight
    ring
  rw [hw, ← hd, kaF, Real.exp_neg (-bb * rhF X x0 z), div_eq_mul_inv]
  ring
end GlobalTheory.KronSolve
