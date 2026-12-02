-- Prove2me | solution 1 for PositivityTheory.Xgn.SmallPotentialLimit.pts_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:20.1583+00:00
-- url     : https://prove2.me/submissions/7c4d7eb1-0145-4128-ad12-e36439aed4e9

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Theorems.hex_1c.hex_20.Thm_PositivityTheory_Xgn_SmallPotentialLimit_pts_congr
import Theorems.hex_82.hex_e1.Thm_PositivityTheory_Xgn_SmallPotentialLimit_isC2At_of_isPotential
import Theorems.hex_19.hex_0d.Thm_PositivityTheory_Xgn_SmallPotentialLimit_defect_integrable
import Theorems.hex_63.hex_a5.Thm_PositivityTheory_Xgn_SmallPotentialLimit_line_samePot
import Theorems.hex_8e.hex_ac.Thm_PositivityTheory_Xgn_SmallPotentialLimit_preimage_null
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_88.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_PB_anSys_open_basics
import Theorems.hex_67.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_congr_samePot
import Theorems.hex_15.hex_7f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_mInt__6df43e64201d
import Theorems.hex_c4.hex_62.Thm_ReciprocityTheory_AnForm_M_degreeFormulaInt
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_ca.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resBridge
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
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SmallPotentialLimit
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {D : ℕ} {σ : Type} {S : AnSys D σ}
  {P : Ideal (MRing ι)} (Re : Realis S P)
namespace PositivityTheory.Xgn.SmallPotentialLimit
theorem _root_.solution (hE : ResExistsStatement) (a₀ : σ) (A : HermLine ι) (w : Fin D → σ) (hA : IsSmoothHerm A)
    (ha : A.a = (Re.ref a₀).a)
    (hph : ∀ x, Re.π x ∈ S.open' → Real.log (A.h (Re.R.lift x x)) =
      Real.log ((Re.ref a₀).h (Re.R.lift x x)) + S.ph a₀ (Re.π x))
    {t : ℝ} (h0 : 0 < t) (h1 : t ≤ S.t₀) :
    ptsIntegral P (pot fun j => Re.line (w j) t)
        (fun z => Real.log (A.h z) - Real.log ((Re.line a₀ t).h z)) =
      Re.deg * mInt S.A (fun i => S.potT (w i) t) (fun y => S.ph a₀ y - S.phT a₀ t y) := by
  have hlog : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      logNorm (A.tensor (Re.line a₀ t).inv).inv 1 z = Real.log (A.h z) - Real.log ((Re.line a₀ t).h z) := by
    intro z hz
    rw [logNorm_inv_one]
    change Real.log (A.h z * ((Re.line a₀ t).h z)⁻¹) = _
    rw [Real.log_mul (A.pos z hz).ne' (inv_ne_zero ((Re.line a₀ t).pos z hz).ne'), Real.log_inv]
    ring
  have hdeg : (A.tensor (Re.line a₀ t).inv).a = 0 := by
    change A.a + -(Re.line a₀ t).a = 0
    rw [ha, Re.line_deg, add_neg_cancel]
  have hΦ : ∀ i, IsPotential S.A (S.potT (w i) t) := fun i =>
    (anSys_open_basics D σ S).2.2.2.1 (w i) t h0 h1
  rw [pts_congr P _ fun z hz => (hlog z hz.1).symm,
    ptsIntegral_eq_mInt' hE resBridge Re.R Re.arith (fun j => Re.line_smooth (w j) t h0 h1)
      (isSmoothHerm_inv (isSmoothHerm_tensor hA (isSmoothHerm_inv (Re.line_smooth a₀ t h0 h1))))
      (isSectionOn_inv_one Re.arith.2.1.1 hdeg),
    ← (degreeFormulaInt S.A Re.R.A Re.π Re.holo Re.deg Re.br Re.degree _ hΦ _
      (defect_integrable S a₀ h0 h1 _ hΦ)).2]
  refine (mInt_congr_samePot D Re.R.X Re.R.A (Re.π ⁻¹' S.open') _ _ _ _ (preimage_null Re)
    (fun i x _ => line_samePot Re (w i) h0 h1 x (Set.mem_univ x))
    (fun i x _ => isC2At_of_isPotential _ (isPotentialPullback S.A Re.R.A Re.π Re.holo _ (hΦ i)) x)
    fun x hx => ?_).1
  rw [hlog _ (Re.R.mem x x (Re.R.mem_U x)).1, hph x hx, Re.line_eq a₀ t h0 h1 x]
  simp only [Function.comp_apply]
  ring
end PositivityTheory.Xgn.SmallPotentialLimit
