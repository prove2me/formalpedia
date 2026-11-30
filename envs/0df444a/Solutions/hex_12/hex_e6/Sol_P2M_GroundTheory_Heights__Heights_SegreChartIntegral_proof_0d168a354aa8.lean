-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreChartIntegral_proof_0d168a354aa8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:37.500128+00:00
-- url     : https://prove2.me/submissions/55dbf0e0-8d00-48c0-9255-bcc75d6700b1

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_bb.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreCoordGoodProj
import Definitions.hex_e1.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralProjIndep
import Definitions.hex_5f.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralSegreChartProj
import Definitions.hex_83.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartIntegral
import Theorems.hex_0f.hex_03.Thm_P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsSheet ptsIntegral
  ptsIntegralAt sheetDensity fibre maDensity mixedDisc cxHessian pot segre mcPts goodProjExists)
namespace GroundTheory.Heights₂.Heights
namespace SegreChartIntegral
theorem _root_.solution (hGood : SegreCoordGoodProj.Statement)
    (hIndep : PtsIntegralProjIndep.Statement) (hChart : PtsIntegralSegreChartProj.Statement) :
    SegreChartIntegral.Statement := by
  classical
  intro K _ _ ι _ P e m σ i L g δ G Φ hP hL hg hδ hsupp hgerm
  have hex : ∃ Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1 + 1) → ℂ), IsGoodProj P Ψ :=
    goodProjExists K ι P (e + 1) hP
  have hpts : ptsIntegral P (pot L) g = ptsIntegralAt P hex.choose (pot L) g := by
    unfold ptsIntegral
    rw [dif_pos hex]
  rw [hpts]
  by_cases hne : ∃ z ∈ mcPts P, segre z i ≠ 0
  · obtain ⟨Ψ, hΨ, hΨ0⟩ := hGood K ι P (e + 1) i hP hne
    rw [hIndep K ι P (e + 1) _ Ψ L g hP hex.choose_spec hΨ hL hg]
    exact hChart K ι P e m σ i L g Ψ G Φ hP hL hg hΨ hΨ0 hgerm
  · push Not at hne

    have hset : segreChartSet P σ i = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, hz, hzi, -⟩
      rw [hne z hz] at hzi
      exact zero_ne_one hzi
    have hcomp : segreChartComponents P σ i = ∅ := by
      ext J
      simp only [mem_segreChartComponents, Finset.notMem_empty, iff_false]
      intro hJ
      have htop : segreChartIdeal P σ i = ⊤ := by
        rw [segreChartIdeal, hset]
        exact MvPolynomial.vanishingIdeal_empty
      rw [htop] at hJ
      exact hJ.1.1.ne_top (top_le_iff.1 hJ.1.2)
    rw [hcomp, Finset.sum_empty]

    have hin : ∀ z ∈ mcPts P, ‖segre z i‖ < δ * ‖segre z‖ := by
      intro z hz
      rw [hne z hz, norm_zero]
      choose j hj using hz.1
      have hj' : segre z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hj k
      exact mul_pos hδ (norm_pos_iff.2 fun h0 => hj' (congrFun h0 j))
    have hterm : ∀ y w, sheetDensity P hex.choose (pot L) g y w = 0 := by
      intro y w
      unfold sheetDensity
      split_ifs with hγ
      · have hs : IsSheet P hex.choose y w hγ.choose := hγ.choose_spec
        rcases hsupp with hg0 | hp0
        · rw [hg0 _ (hin _ hs.2.self_of_nhds.2.1), zero_mul]
        · rw [maDensity_eq_zero_of_eventuallyEq_zero _ _ ?_, mul_zero]
          filter_upwards [hs.2] with y' hy'
          exact hp0 _ (hin _ hy'.2.1)
      · rfl
    unfold ptsIntegralAt
    simp [hterm]
end SegreChartIntegral
end GroundTheory.Heights₂.Heights
