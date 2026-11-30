-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_comp_3b339a83f4fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:16.109982+00:00
-- url     : https://prove2.me/submissions/9782f1c6-d332-4755-b88b-6446ff917361

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_2d.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_comp_chart_eventuallyEq_51bbb58293c5
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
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
theorem _root_.solution (hf : HoloMap B A f) {g : Z → ℝ} (hg : A.Smooth g) : B.Smooth (g ∘ f) := by
  intro j y hy
  obtain ⟨k, hk⟩ := A.cover (f ((B.chart j).symm y))
  have hτ : ContDiffAt ℝ ∞ (A.chart k ∘ f ∘ (B.chart j).symm) y :=
    (show AnalyticAt ℝ (A.chart k ∘ f ∘ (B.chart j).symm) y from
      (hf.2 j k y ⟨hy.1, hk⟩).restrictScalars).contDiffAt
  have hmem : (A.chart k).target ∩ (A.chart k).symm ⁻¹' Set.univ ∈
      𝓝 ((A.chart k ∘ f ∘ (B.chart j).symm) y) := by
    rw [Set.preimage_univ, Set.inter_univ]
    exact (A.chart k).open_target.mem_nhds ((A.chart k).map_source hk)
  exact (((hg k).contDiffAt hmem).comp y hτ).congr_of_eventuallyEq
    (comp_chart_eventuallyEq hf g j k hy.1 hk) |>.contDiffWithinAt
end GroundTheory.Heights₂.Heights.AnalyticLimit
