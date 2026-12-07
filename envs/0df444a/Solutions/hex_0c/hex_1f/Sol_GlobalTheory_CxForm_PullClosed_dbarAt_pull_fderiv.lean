-- Prove2me | solution 1 for GlobalTheory.CxForm.PullClosed.dbarAt_pull_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:33:18.37161+00:00
-- url     : https://prove2.me/submissions/dff57b50-cc2c-4699-bc60-4fb55252acb4

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
import Theorems.hex_69.hex_a3.Thm_GlobalTheory_CxForm_PullClosed_analyticOnNhd_of_holo
import Theorems.hex_c5.hex_4f.Thm_GlobalTheory_CxForm_PullClosed_diff_and_closed
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullClosed
open GlobalTheory.CxForm.FormMul
variable {n m : ℕ}
open Set Filter Topology
open scoped ComplexConjugate ContDiff
set_option autoImplicit false
variable {n m : ℕ}
namespace GlobalTheory.CxForm.PullClosed
namespace _root_.GlobalTheory.CxForm.PullClosed
theorem _root_.solution : ∀ {n m : ℕ}
    {φ : _root_.ReciprocityTheory.L2DbarEstimates.V n → _root_.ReciprocityTheory.L2DbarEstimates.V m} {U : Set (_root_.ReciprocityTheory.L2DbarEstimates.V n)}, IsOpen U → DifferentiableOn ℂ φ U →
    ∀ {v : _root_.ReciprocityTheory.L2DbarEstimates.V n}, v ∈ U → ∀ (θ : _root_.GlobalTheory.CxForm.Alt m),
      _root_.GlobalTheory.CxForm.dbarAt (fun x => _root_.GlobalTheory.CxForm.pull (fderiv ℂ φ x) θ) v = 0 := by
  intro n m φ U hU hφ v hv θ
  exact (_root_.GlobalTheory.CxForm.PullClosed.diff_and_closed
    ((_root_.GlobalTheory.CxForm.PullClosed.analyticOnNhd_of_holo hU hφ v hv).contDiffAt) θ).2
end _root_.GlobalTheory.CxForm.PullClosed
end GlobalTheory.CxForm.PullClosed
