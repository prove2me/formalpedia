-- Prove2me | solution 1 for GlobalTheory.StdProjChart.exists_stdChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:53.663382+00:00
-- url     : https://prove2.me/submissions/d87b2559-2a8c-4ee7-960e-a26e5c029f41

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudy
import Theorems.hex_c5.hex_58.Thm_GlobalTheory_StdProjChart_exists_of_bijective
import Theorems.hex_ba.hex_7f.Thm_GlobalTheory_StdProjChart_bijective_ratio
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_12.hex_77.Thm_GlobalTheory_ProjAn_fubiniStudyWeight_projPoint
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_ProjSpace_hermitianTwistingSheaf_weight
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdProjChart
namespace GlobalTheory.StdProjChart
theorem _root_.solution : ∀ N : ℕ, ∃ (c : AlgChart (PSpace.str ℂ N) (RingHom.id ℂ) N) (i : (ProjSpace.hermitianTwistingSheaf ℂ N).B.ι), c.e.source = ptsIn (PSpace.str ℂ N) (RingHom.id ℂ) (ProjSpace.chart ℂ N 0) ∧ c.e.target = Set.univ ∧ c.e.source ⊆ ptsIn (PSpace.str ℂ N) (RingHom.id ℂ) ((ProjSpace.hermitianTwistingSheaf ℂ N).B.U i) ∧ ∀ v, ((ProjSpace.hermitianTwistingSheaf ℂ N).φ (RingHom.id ℂ)).φ i (c.e.symm v) = Real.log (1 + ‖v‖ ^ 2) := by
  intro N
  obtain ⟨c, hs, ht, hev⟩ := exists_of_bijective (RingHom.id ℂ) (ProjSpace.isAffineOpen_chart ℂ N 0)
    (fun a => ProjSpace.ratio ℂ N 0 ((0 : Fin (N + 1)).succAbove a)) (bijective_ratio ℂ N 0)
  refine ⟨c, (0 : Fin (N + 1)), hs, ht, hs.le, fun v => ?_⟩
  rw [ProjSpace.hermitianTwistingSheaf_weight]
  have hy : c.e.symm v ∈ ptsIn (PSpace.str ℂ N) (RingHom.id ℂ) (ProjSpace.chart ℂ N 0) := by
    rw [← hs]
    exact c.e.map_target (by rw [ht]; exact Set.mem_univ v)
  obtain ⟨w, hw⟩ := projPt_surjective (N := N) (RingHom.id ℂ) (c.e.symm v)
  have hw0 : IsUnit (w.1 0) := by
    rw [← le_pt_preimage_chart_iff (RingHom.id ℂ) w.1 w.2 0]
    have h' := hy
    rw [← hw] at h'
    exact h'
  have hrat : ∀ a : Fin N, v.ofLp a = w.1 a.succ / w.1 0 := by
    intro a
    have h1 := hev v a
    rw [← hw] at h1
    rw [← h1]
    have h2 := valR_pt_ratio (N := N) (RingHom.id ℂ) w.1 w.2 hw0 ((0 : Fin (N + 1)).succAbove a)
    show valR (ProjSpace.pt (RingHom.id ℂ) w.1 w.2) _ _ = _
    rw [h2, Fin.succAbove_zero, Ring.inverse_eq_inv', div_eq_mul_inv]
  have key := ProjAn.fubiniStudyWeight_projPoint ℂ (RingHom.id ℂ) N w 0 hw0.ne_zero
  rw [hw] at key
  refine key.trans ?_
  congr 1
  rw [Fin.sum_univ_succ, div_self hw0.ne_zero, norm_one, one_pow, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hrat a]
end GlobalTheory.StdProjChart
