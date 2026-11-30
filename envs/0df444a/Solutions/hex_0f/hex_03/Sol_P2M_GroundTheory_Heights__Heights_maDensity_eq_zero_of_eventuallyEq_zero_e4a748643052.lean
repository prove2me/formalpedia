-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_maDensity_eq_zero_of_eventuallyEq_zero_e4a748643052
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:26.636043+00:00
-- url     : https://prove2.me/submissions/5133523c-97b3-4295-9cda-2e75bf07aebc

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_bb.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreCoordGoodProj
import Definitions.hex_e1.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralProjIndep
import Definitions.hex_5f.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsIntegralSegreChartProj
import Definitions.hex_83.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartIntegral
import Theorems.hex_1e.hex_b0.Thm_ReciprocityTheory_AnForm_A_mdisc_update_smul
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
theorem _root_.solution {D : ℕ} (φ : Fin (D + 1) → (Fin (D + 1) → ℂ) → ℝ)
    (y : Fin (D + 1) → ℂ) (h : φ 0 =ᶠ[𝓝 y] 0) : maDensity φ y = 0 := by
  have hH : fderiv ℝ (fderiv ℝ (φ 0)) y = 0 := by
    rw [(h.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  have hC : cxHessian (φ 0) y = 0 := by
    ext a b
    simp [cxHessian, hH]
  have hU : (fun k => cxHessian (φ k) y) =
      Function.update (fun k => cxHessian (φ k) y) 0 ((0 : ℂ) • (0 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ)) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      simp [hC]
    · simp [Function.update_of_ne hk]
  have hM : mixedDisc (fun k => cxHessian (φ k) y) = 0 := by
    have hdef : mixedDisc (fun k => cxHessian (φ k) y) = ReciprocityTheory.AnForm.mdisc (fun k => cxHessian (φ k) y) :=
      rfl
    rw [hdef, hU, ReciprocityTheory.AnForm.A.mdisc_update_smul, zero_mul]
  simp [maDensity, hM]
end GroundTheory.Heights₂.Heights
