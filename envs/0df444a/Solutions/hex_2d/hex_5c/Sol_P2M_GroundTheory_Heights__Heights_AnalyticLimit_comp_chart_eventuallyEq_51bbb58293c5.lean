-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_comp_chart_eventuallyEq_51bbb58293c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:10.18567+00:00
-- url     : https://prove2.me/submissions/e5223b45-d949-4555-9659-81a88d4d1ba5

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
import Theorems.hex_0a.hex_79.Thm_ReciprocityTheory_AnForm_M_holoMap_preimage_mem_nhds
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential HoloMap IsDegreeOff mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe (compat_chart contDiffAt_comp_symm)
noncomputable section
variable {D E : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {B : FinHolAtlas D Y} {A : FinHolAtlas E Z} {f : Y → Z}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (hf : HoloMap B A f) (g : Z → ℝ) (j : Fin B.n) (k : Fin A.n)
    {y : Fin D → ℂ} (hy : y ∈ (B.chart j).target)
    (hk : f ((B.chart j).symm y) ∈ (A.chart k).source) :
    (g ∘ f) ∘ (B.chart j).symm =ᶠ[𝓝 y]
      (g ∘ (A.chart k).symm) ∘ (A.chart k ∘ f ∘ (B.chart j).symm) := by
  filter_upwards [ReciprocityTheory.AnForm.M.holoMap_preimage_mem_nhds hf j k hy hk] with z hz
  simp only [Function.comp_apply, (A.chart k).left_inv hz.2]
end GroundTheory.Heights₂.Heights.AnalyticLimit
