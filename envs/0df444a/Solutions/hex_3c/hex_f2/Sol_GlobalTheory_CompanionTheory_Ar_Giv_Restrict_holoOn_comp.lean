-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.holoOn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:27:40.237691+00:00
-- url     : https://prove2.me/submissions/d45d990f-ddd7-48dd-8b05-53595eae3cc3

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e e' : ℕ} {Y : Type} [TopologicalSpace Y] (B : FinHolAtlas e' Y)
    (A : FinHolAtlas e X) {h : Y → X} (hh : HoloMap B A h) {U : Set X} {g : X → ℂ}
    (hg : A.HoloOn U g) : B.HoloOn (h ⁻¹' U) (g ∘ h) := by
  intro j z ⟨hz, hzU⟩
  obtain ⟨k, hk⟩ := A.cover (h ((B.chart j).symm z))
  have hτ : AnalyticAt ℂ (A.chart k ∘ h ∘ (B.chart j).symm) z := hh.2 j k z ⟨hz, hk⟩
  have hgk : AnalyticAt ℂ (g ∘ (A.chart k).symm) ((A.chart k ∘ h ∘ (B.chart j).symm) z) :=
    hg k _ ⟨(A.chart k).map_source hk, by
      show (A.chart k).symm (A.chart k (h ((B.chart j).symm z))) ∈ U
      rw [(A.chart k).left_inv hk]; exact hzU⟩
  refine (hgk.comp hτ).congr ?_
  have hc : ContinuousAt (h ∘ (B.chart j).symm) z :=
    hh.1.continuousAt.comp ((B.chart j).continuousAt_symm hz)
  filter_upwards [hc.preimage_mem_nhds ((A.chart k).open_source.mem_nhds hk)] with z' hz'
  simp only [Function.comp_apply]
  rw [(A.chart k).left_inv (show h ((B.chart j).symm z') ∈ _ from hz')]
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
