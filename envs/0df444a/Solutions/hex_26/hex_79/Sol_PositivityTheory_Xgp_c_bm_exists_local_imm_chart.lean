-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_local.imm_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:20:56.914056+00:00
-- url     : https://prove2.me/submissions/2d19fff5-b044-41ba-888a-6d4723041fe1

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Theorems.hex_5d.hex_9b.Thm_PositivityTheory_Xgp_c_bm_exists_local_not_top
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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


section
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
private theorem fderiv_pi_apply {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype Q]
    {G : E → Q → ℂ} {y : E} (hG : DifferentiableAt ℂ G y) (q : Q) (w : E) :
    fderiv ℂ G y w q = fderiv ℂ (fun z => G z q) y w := by
  have h1 : (fun z => G z q) = (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Q => ℂ) q) ∘ G := rfl
  rw [h1, fderiv_comp y (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Q => ℂ) q).differentiableAt hG,
    ContinuousLinearMap.fderiv]
  rfl
end PositivityTheory.Xgp.c_bm_exists_local
end

set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.c_bm_exists_local
theorem _root_.solution {P : Ideal (MRing ι)} {D : ℕ} (R : AnLogRes P ⊤ D) (x : R.X) (j : Fin R.A.n) (y : Fin D → ℂ)
    (hyt : y ∈ (R.A.chart j).target) (hxU : (R.A.chart j).symm y ∈ R.U x) (w : Fin D → ℂ) (c : K → ℂ)
    (hc : fderiv ℂ (fun y' => R.lift x ((R.A.chart j).symm y')) y w =
      torusSmul c (R.lift x ((R.A.chart j).symm y))) : w = 0 := by
  classical
  have hx'src : (R.A.chart j).symm y ∈ (R.A.chart j).source := (R.A.chart j).map_target hyt
  have hyx' : R.A.chart j ((R.A.chart j).symm y) = y := (R.A.chart j).right_inv hyt
  have hmem := R.mem ((R.A.chart j).symm y) ((R.A.chart j).symm y) (R.mem_U _)
  choose p hp using hmem.1
  have himm := R.immersion ((R.A.chart j).symm y) (not_top _) p hp j hx'src
  rw [hyx'] at himm
  have hdiffq : ∀ q, DifferentiableAt ℂ (fun z => R.lift x ((R.A.chart j).symm z) q) y := fun q =>
    (R.holo x q j y ⟨hyt, hxU⟩).differentiableAt
  have hdiff : DifferentiableAt ℂ (fun z => R.lift x ((R.A.chart j).symm z)) y :=
    differentiableAt_pi.mpr hdiffq
  obtain ⟨c0, hc0, hc0eq⟩ := R.compat x ((R.A.chart j).symm y) ((R.A.chart j).symm y) ⟨hxU, R.mem_U _⟩
  have hb : ∀ k, R.lift x ((R.A.chart j).symm y) ⟨k, p k⟩ ≠ 0 := by
    intro k
    rw [hc0eq]
    exact mul_ne_zero (hc0 k) (hp k)
  have hgq : ∀ q : Σ k, ι k, DifferentiableAt ℂ
      (fun z => R.lift x ((R.A.chart j).symm z) q / R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩) y := by
    intro q
    simp only [div_eq_mul_inv]
    exact (hdiffq q).mul ((hdiffq ⟨q.1, p q.1⟩).inv (hb q.1))
  have hopen : IsOpen ((R.A.chart j).target ∩
      (R.A.chart j).symm ⁻¹' (R.U x ∩ R.U ((R.A.chart j).symm y))) :=
    (R.A.chart j).continuousOn_symm.isOpen_inter_preimage (R.A.chart j).open_target
      ((R.isOpen_U x).inter (R.isOpen_U _))
  have hev : (fun z => affCoord p (R.lift x ((R.A.chart j).symm z))) =ᶠ[𝓝 y]
      (fun z => affCoord p (R.lift ((R.A.chart j).symm y) ((R.A.chart j).symm z))) := by
    filter_upwards [hopen.mem_nhds ⟨hyt, hxU, R.mem_U _⟩] with z hz
    obtain ⟨c1, hc1, hc1eq⟩ := R.compat x ((R.A.chart j).symm y) _ hz.2
    rw [hc1eq]
    funext q
    simp only [affCoord]
    exact mul_div_mul_left _ _ (hc1 q.1)
  have hker : fderiv ℂ (fun z => affCoord p (R.lift x ((R.A.chart j).symm z))) y =
      fderiv ℂ (fun z => affCoord p (R.lift ((R.A.chart j).symm y) ((R.A.chart j).symm z))) y :=
    hev.fderiv_eq
  have hcomp : ∀ r : Σ k, ι k, fderiv ℂ (fun z => R.lift x ((R.A.chart j).symm z) r) y w =
      c r.1 * R.lift x ((R.A.chart j).symm y) r := by
    intro r
    rw [← fderiv_pi_apply hdiff r w, hc]
    rfl
  have hmain : ∀ q : Σ k, ι k,
      fderiv ℂ (fun z => R.lift x ((R.A.chart j).symm z) q / R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩) y w
        = 0 := by
    intro q
    have hbd := hdiffq ⟨q.1, p q.1⟩
    have hbne := hb q.1
    have hg := hgq q
    have hcq := hcomp q
    have hcr := hcomp ⟨q.1, p q.1⟩
    have hbev := hbd.continuousAt.eventually_ne hbne
    have hprod : ((fun z => R.lift x ((R.A.chart j).symm z) q / R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩) *
        (fun z => R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩)) =ᶠ[𝓝 y]
        fun z => R.lift x ((R.A.chart j).symm z) q := by
      filter_upwards [hbev] with z hz
      exact div_mul_cancel₀ _ hz
    have e : fderiv ℂ ((fun z => R.lift x ((R.A.chart j).symm z) q / R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩) *
        (fun z => R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩)) y =
        fderiv ℂ (fun z => R.lift x ((R.A.chart j).symm z) q) y := hprod.fderiv_eq
    rw [fderiv_mul hg hbd] at e
    have e2 := congrArg (fun T => T w) e
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hcq, hcr] at e2
    have h3 : R.lift x ((R.A.chart j).symm y) q / R.lift x ((R.A.chart j).symm y) ⟨q.1, p q.1⟩ *
        (c q.1 * R.lift x ((R.A.chart j).symm y) ⟨q.1, p q.1⟩) = c q.1 * R.lift x ((R.A.chart j).symm y) q := by
      field_simp
    have h4 : R.lift x ((R.A.chart j).symm y) ⟨q.1, p q.1⟩ *
        fderiv ℂ (fun z => R.lift x ((R.A.chart j).symm z) q / R.lift x ((R.A.chart j).symm z) ⟨q.1, p q.1⟩) y w
        = 0 := by
      linear_combination e2 - h3
    exact (mul_eq_zero.mp h4).resolve_left hbne
  have hdiffA : DifferentiableAt ℂ (fun z => affCoord p (R.lift x ((R.A.chart j).symm z))) y :=
    differentiableAt_pi.mpr fun q => hgq q
  have hw : fderiv ℂ (fun z => affCoord p (R.lift x ((R.A.chart j).symm z))) y w = 0 := by
    funext q
    rw [fderiv_pi_apply hdiffA q w]
    exact hmain q
  have hw' : fderiv ℂ (fun z => affCoord p (R.lift ((R.A.chart j).symm y) ((R.A.chart j).symm z))) y w = 0 := by
    rw [← hker]
    exact hw
  exact LinearMap.ker_eq_bot'.mp himm w hw'
end PositivityTheory.Xgp.c_bm_exists_local
