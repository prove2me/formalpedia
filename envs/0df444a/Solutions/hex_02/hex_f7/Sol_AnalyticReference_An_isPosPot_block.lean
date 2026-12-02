-- Prove2me | solution 1 for AnalyticReference.An.isPosPot_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:28:48.466062+00:00
-- url     : https://prove2.me/submissions/ac8ba32b-dd7f-43d7-bbd0-70d8e8425c8d

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_67.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicAtlasCoordCompatStatement
import Definitions.hex_53.hex_de.Def_Development_WeilBound_CoreStatements_CentralCharts_IsPosPotBlock
import Theorems.hex_63.hex_87.Thm_AnalyticReference_An_fs_single_h
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_95.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_contDiffAt_log_h
import Theorems.hex_61.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_fderiv_affCoord_torus
import Theorems.hex_31.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_levi_fs_pos
import Theorems.hex_3f.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_fsHerm_isSmoothHerm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
import Theorems.hex_52.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHerm_h_2fda21fa2b8a
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
namespace AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}
private theorem fsHerm_unit_h_eq_sqrt_sum_sq {ι : Type} [Fintype ι] (u : (Σ _ : Unit, ι) → ℂ) :
    (fsHerm (fun _ : Unit => ι) fun _ => 1).h u = Real.sqrt (∑ i, ‖u ⟨(), i⟩‖ ^ 2) := by
  rw [fsHerm_h]
  simp [refNorm, Real.sqrt_eq_rpow]
private theorem differentiableAt_div_coord_of_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q : Type} [Fintype Q]
    {τ : E → Q → ℂ} {y : E} (hτd : DifferentiableAt ℂ τ y) (q₀ : Q) (h0 : τ y q₀ ≠ 0) :
    DifferentiableAt ℂ (fun v q => τ v q / τ v q₀) y := by
  rw [differentiableAt_pi]
  intro q
  have hq : DifferentiableAt ℂ (fun v => τ v q) y := (differentiableAt_pi.1 hτd) q
  have h₀ : DifferentiableAt ℂ (fun v => τ v q₀) y := (differentiableAt_pi.1 hτd) q₀
  simp only [div_eq_mul_inv]
  exact hq.fun_mul (h₀.fun_inv h0)
end AnalyticReference.An
end
end

set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.PB
variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}
namespace AnalyticReference.An
theorem _root_.solution (R : AnLogRes P ⊤ n) (k₀ : K)
    (himm : ∀ (x : R.X) (p : J k₀), R.lift x x ⟨k₀, p⟩ ≠ 0 → ∀ j, x ∈ (R.A.chart j).source →
      (fderiv ℂ (fun (v : Fin n → ℂ) (i : J k₀) => R.lift x ((R.A.chart j).symm v) ⟨k₀, i⟩ /
        R.lift x ((R.A.chart j).symm v) ⟨k₀, p⟩) (R.A.chart j x)).ker = ⊥) :
    IsPosPot R.A (potOf R (fsHerm J (Pi.single k₀ 1))) := by
  intro x j y hy w hw
  obtain ⟨hyt, hyU⟩ := hy
  let τ : (Fin n → ℂ) → (Σ _ : Unit, J k₀) → ℂ :=
    fun v q => R.lift x ((R.A.chart j).symm v) ⟨k₀, q.2⟩
  let ψ : ((Σ _ : Unit, J k₀) → ℂ) → ℝ :=
    fun u => Real.log ((fsHerm (fun _ : Unit => J k₀) fun _ => 1).h u)
  have hfun : (potOf R (fsHerm J (Pi.single k₀ 1))).φ x ∘ (R.A.chart j).symm = ψ ∘ τ := by
    funext v
    simp only [Function.comp, potOf, ψ, τ]
    rw [fs_single_h, fsHerm_unit_h_eq_sqrt_sum_sq]
  rw [hfun]
  have hmem := R.mem x _ hyU
  obtain ⟨p, hp⟩ := hmem.1 k₀
  have hτan : AnalyticAt ℂ τ y := by
    rw [analyticAt_pi_iff]
    intro q
    exact R.holo x ⟨k₀, q.2⟩ j y ⟨hyt, hyU⟩
  have hτne : ∀ k : Unit, ∃ i, τ y ⟨k, i⟩ ≠ 0 := fun _ => ⟨p, hp⟩
  have hsm : ContDiffAt ℝ 2 ψ (τ y) :=
    GlobalTheory.CompanionTheory.Ar.PB.PosFs.contDiffAt_log_h (GlobalTheory.CompanionTheory.Ar.PB.StepW.fsHerm_isSmoothHerm _ _ _) hτne
  rw [levi_comp w hτan hsm]
  apply GlobalTheory.CompanionTheory.Ar.PB.PosFs.levi_fs_pos hτne
  intro c hc
  apply hw
  set y' := (R.A.chart j).symm y with hy'eq
  have hy'src : y' ∈ (R.A.chart j).source := (R.A.chart j).map_target hyt
  have hcy : (R.A.chart j) y' = y := (R.A.chart j).right_inv hyt
  have hUy' : y' ∈ R.U y' := R.mem_U y'
  obtain ⟨c', hc'ne, hc'eq⟩ := R.compat x y' y' ⟨hyU, hUy'⟩
  have hp' : R.lift y' y' ⟨k₀, p⟩ ≠ 0 := by
    intro h
    apply hp
    show R.lift x y' ⟨k₀, p⟩ = 0
    rw [hc'eq]
    simp [h]
  have hker := himm y' p hp' j hy'src
  rw [hcy] at hker
  let ρ : (Fin n → ℂ) → J k₀ → ℂ := fun v i =>
    R.lift x ((R.A.chart j).symm v) ⟨k₀, i⟩ / R.lift x ((R.A.chart j).symm v) ⟨k₀, p⟩
  have hev : (fun (v : Fin n → ℂ) (i : J k₀) => R.lift y' ((R.A.chart j).symm v) ⟨k₀, i⟩ /
      R.lift y' ((R.A.chart j).symm v) ⟨k₀, p⟩) =ᶠ[𝓝 y] ρ := by
    have hcont := (R.A.chart j).continuousAt_symm hyt
    have hnb : (R.A.chart j).symm ⁻¹' (R.U x ∩ R.U y') ∈ 𝓝 y :=
      hcont.preimage_mem_nhds (((R.isOpen_U x).inter (R.isOpen_U y')).mem_nhds ⟨hyU, hUy'⟩)
    filter_upwards [hnb] with v hv
    obtain ⟨d, hdne, hdeq⟩ := R.compat x y' _ hv
    funext i
    simp only [ρ, hdeq]
    rw [mul_div_mul_left _ _ (hdne k₀)]
  have hτd : DifferentiableAt ℂ τ y := hτan.differentiableAt
  let g : (Fin n → ℂ) → (Σ _ : Unit, J k₀) → ℂ := fun v => affCoord (fun _ : Unit => p) (τ v)
  have hg0 : fderiv ℂ g y w = 0 :=
    GlobalTheory.CompanionTheory.Ar.PB.PosFs.fderiv_affCoord_torus (fun _ : Unit => p) hτd (fun _ => hp) hc
  have hgd : DifferentiableAt ℂ g y := differentiableAt_div_coord_of_ne_zero hτd ⟨(), p⟩ hp
  let L : ((Σ _ : Unit, J k₀) → ℂ) →L[ℂ] (J k₀ → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨(), i⟩ : Σ _ : Unit, J k₀)
  have hρ : ρ = L ∘ g := rfl
  have hρ0 : fderiv ℂ ρ y w = 0 := by
    rw [hρ, fderiv_comp y L.differentiableAt hgd, L.fderiv]
    simp [hg0]
  have hmk : w ∈ LinearMap.ker (fderiv ℂ (fun (v : Fin n → ℂ) (i : J k₀) =>
      R.lift y' ((R.A.chart j).symm v) ⟨k₀, i⟩ / R.lift y' ((R.A.chart j).symm v) ⟨k₀, p⟩) y :
        (Fin n → ℂ) →ₗ[ℂ] (J k₀ → ℂ)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hev.fderiv_eq]
    exact hρ0
  rw [hker] at hmk
  exact (Submodule.mem_bot ℂ).1 hmk
end AnalyticReference.An
