-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_phReg_le_05102adc0014
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:36.88718+00:00
-- url     : https://prove2.me/submissions/6538e90f-39b5-4d8e-8edb-3c2e2c406d38

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_d5.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_boundedPsh_ball_subset_626eab9df805
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b
import Theorems.hex_a0.hex_8f.Thm_ReciprocityTheory_AnForm_A_mollify_thm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {X : Type} [TopologicalSpace X] {D : ℕ} {A : FinHolAtlas D X} (B : BoundedPshData A)
  (ρ : Mollifier D)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {δ t Q Cb : ℝ}
    (hδ : ∀ j, cthickening δ ((B.chart j) '' closure (B.mid j)) ⊆ (B.chart j).target)
    (hQ : ∀ j, ∀ y ∈ cthickening δ ((B.chart j) '' closure (B.mid j)), |B.q j y| ≤ Q)
    (hCb : ∀ x, |B.ph x| ≤ Cb) (ht : 0 < t) (htδ : t ≤ δ) (j : Fin B.N) {x : X} (hx : x ∈ B.mid j) :
    B.phReg ρ t j x ≤ 2 * Q + Cb := by
  have hz : B.chart j x ∈ shrink (B.chart j).target t :=
    (boundedPsh_ball_subset B htδ j (subset_closure hx)).trans (hδ j)
  have hmol := ReciprocityTheory.AnForm.A.mollify_thm D ρ (B.chart j).target (B.u j) (B.chart j).open_target
    (B.u_psh j)
  have e1 := ((hmol.1 t ht).2.2.2 _ hz).2
  have e2 : ReciprocityTheory.AnForm.A.polyMax (B.u j) (B.chart j x) t ≤ Q + Cb := by
    unfold ReciprocityTheory.AnForm.A.polyMax
    apply csSup_le ((nonempty_closedBall.2 ht.le).image _)
    rintro _ ⟨y, hy, rfl⟩
    have f1 := hQ j y (boundedPsh_ball_subset B htδ j (subset_closure hx) hy)
    have f2 := hCb ((B.chart j).symm y)
    have f3 := le_abs_self (B.q j y)
    have f4 := le_abs_self (B.ph ((B.chart j).symm y))
    simp only [BoundedPshData.u, PotentialCharts.chartFun]
    linarith
  have e3 := hQ j _ (self_subset_cthickening _ (mem_image_of_mem _ (subset_closure hx)))
  have e4 := neg_abs_le (B.q j (B.chart j x))
  simp only [BoundedPshData.phReg, BoundedPshData.smoothed]
  linarith
end GroundTheory.Heights₂.Heights.LowerBoundFree
