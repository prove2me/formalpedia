-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Push.cxHessian_eq_of_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:43:18.471511+00:00
-- url     : https://prove2.me/submissions/b622fd15-1ee0-4f35-a672-f18151ac29d7

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_a6.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETailMass
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_eb.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeSheet
import Definitions.hex_c8.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreFinite
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
import Definitions.hex_be.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeI
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Definitions.hex_8e.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensDivJacN
import Definitions.hex_f8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartIntegralPotentialLocallyFinite
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_41.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_coord
import Theorems.hex_3e.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_cxHessian_add_re
import Theorems.hex_a5.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_cxHessian_congr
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Push
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv.Push
theorem _root_.solution (L : HermLine ι) (r : ℝ) {γ γ' : (Fin e → ℂ) → (Σ k, ι k) → ℂ}
    {y : Fin e → ℂ} (hγ : AnalyticAt ℂ γ y) (hγ' : AnalyticAt ℂ γ' y)
    (hy : ∀ k, ∃ i, γ y ⟨k, i⟩ ≠ 0)
    (hrel : ∀ᶠ y' in 𝓝 y, ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ γ' y' = bsmul c (γ y'))
    {ψ : (Fin e → ℂ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ y) {G₁ : (Fin e → ℂ) → ℂ}
    (hG₁ : AnalyticAt ℂ G₁ y)
    (hpot : ∀ᶠ y' in 𝓝 y, ψ y' - r * Real.log (L.h (γ y')) = (G₁ y').re) :
    cxHessian (fun y' => r * Real.log (L.h (γ' y'))) y = cxHessian ψ y := by
  choose i0 hi0 using hy
  set t : K → (Fin e → ℂ) → ℂ := fun k y' => γ' y' ⟨k, i0 k⟩ / γ y' ⟨k, i0 k⟩ with ht_def
  have hcont : ∀ᶠ y' in 𝓝 y, ∀ k, γ y' ⟨k, i0 k⟩ ≠ 0 :=
    eventually_all.mpr fun k => (analyticAt_coord hγ ⟨k, i0 k⟩).continuousAt.eventually_ne (hi0 k)
  have hrel' : ∀ᶠ y' in 𝓝 y, (∀ k, t k y' ≠ 0) ∧ γ' y' = bsmul (fun k => t k y') (γ y') := by
    filter_upwards [hcont, hrel] with y' h1 ⟨c, hc, h2⟩
    have htc : ∀ k, t k y' = c k := by
      intro k
      simp only [ht_def, h2]
      exact mul_div_cancel_right₀ _ (h1 k)
    refine ⟨fun k => by rw [htc k]; exact hc k, ?_⟩
    rw [show (fun k => t k y') = c from funext htc]
    exact h2
  obtain ⟨ht0, -⟩ := hrel'.self_of_nhds
  have htan : ∀ k, AnalyticAt ℂ (t k) y := fun k =>
    (analyticAt_coord hγ' ⟨k, i0 k⟩).div (analyticAt_coord hγ ⟨k, i0 k⟩) (hi0 k)
  set G : (Fin e → ℂ) → ℂ :=
    fun y' => (∑ k, ((r * (L.a k : ℝ) : ℝ) : ℂ) * Complex.log (t k y' / t k y)) - G₁ y' with hG
  set C : ℝ := ∑ k, r * (L.a k : ℝ) * Real.log ‖t k y‖ with hC
  have hGan : AnalyticAt ℂ G y := by
    refine AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ?_) hG₁
    refine ((htan k).div analyticAt_const (ht0 k)).clog ?_
    show t k y / t k y ∈ Complex.slitPlane
    rw [div_self (ht0 k)]
    exact Complex.one_mem_slitPlane
  have heq : (fun y' => r * Real.log (L.h (γ' y'))) =ᶠ[𝓝 y] fun y' => ψ y' + (G y').re + C := by
    filter_upwards [hrel', hcont, hpot] with y' ⟨hc, hr⟩ hγ0 hp
    have hpos : 0 < L.h (γ y') := L.pos _ fun k => ⟨i0 k, hγ0 k⟩
    have hsm : L.h (bsmul (fun k => t k y') (γ y')) = (∏ k, ‖t k y'‖ ^ L.a k) * L.h (γ y') :=
      L.smul _ _ hc
    have hne : ∀ k, ‖t k y'‖ ^ L.a k ≠ 0 := fun k => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc k))
    have hterm : ∀ k, ((((r * (L.a k : ℝ)) : ℝ) : ℂ) * Complex.log (t k y' / t k y)).re =
        r * (L.a k : ℝ) * Real.log ‖t k y'‖ - r * (L.a k : ℝ) * Real.log ‖t k y‖ := by
      intro k
      rw [Complex.re_ofReal_mul, Complex.log_re, norm_div,
        Real.log_div (norm_ne_zero_iff.mpr (hc k)) (norm_ne_zero_iff.mpr (ht0 k)), mul_sub]
    simp only [hG, hC]
    rw [hr, hsm, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ => hne k) hpos.ne',
      Real.log_prod (fun k _ => hne k), Complex.sub_re, Complex.re_sum, ← hp]
    simp only [Real.log_zpow, hterm, Finset.sum_sub_distrib]
    rw [mul_add, Finset.mul_sum]
    simp only [← mul_assoc]
    ring
  rw [cxHessian_congr heq, cxHessian_add_re C hψ hGan]
end GlobalTheory.CompanionTheory.Ar.Giv.Push
