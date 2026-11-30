-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_proof_37e4f68db33a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:57:39.0741+00:00
-- url     : https://prove2.me/submissions/a5ceabd2-a6b5-48d5-8322-e117a1ddf7b4

import Mathlib
import Definitions.hex_4d.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_66.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeLeviCharts
import Theorems.hex_34.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_contDiffAt_log_h_a3e35970802c
import Theorems.hex_37.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_levi_log_h_torus_ab62492258d0
import Theorems.hex_22.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_analyticAt_sec_d86cbe5b3903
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
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic continuousOn_levi)
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace APrimeLeviCharts
theorem _root_.solution (hP : ProjHoloLocal.Statement) : APrimeLeviCharts.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D M C kc
  classical
  set ψ := C.chart kc with hψ
  have hcompat : ReciprocityTheory.AnForm.M.IsCompatChart M.atlas ψ := C.compat kc
  have hsm : IsSmoothHerm D.A' := D.A'_pos.1
  set φ : ((Σ k, ι k) → ℂ) → ℝ := fun y => Real.log (D.A'.h y) with hφ

  have hsec : ∀ x : M.Xc, ∃ s : M.Xc → (Σ k, ι k) → ℂ, ∃ U : Set M.Xc, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, s y ∈ mcPts (mCoordIdeal D.y) ∧ M.proj (s y) = y) ∧
        ∀ p, M.atlas.HoloOn U fun y => s y p := by
    intro x
    obtain ⟨U, hUo, hxU, s, hs, hsh⟩ := M.sections x
    exact ⟨s, U, hUo, hxU, hs, hsh⟩
  choose sec U hUo hxU hs hsh using hsec

  have hNo : ∀ x, IsOpen (ψ.target ∩ ψ.symm ⁻¹' U x) := fun x =>
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (hUo x)

  have hgan : ∀ x, ∀ u ∈ ψ.target ∩ ψ.symm ⁻¹' U x, AnalyticAt ℂ (fun u => sec x (ψ.symm u)) u :=
    fun x u hu => APrimeLeviCharts.analyticAt_sec M hcompat (hUo x) (hsh x) hu.1 hu.2
  have hgC : ∀ x, ∀ u ∈ ψ.target ∩ ψ.symm ⁻¹' U x, ContDiffAt ℝ 2 (φ ∘ fun u => sec x (ψ.symm u)) u :=
    fun x u hu => (APrimeLeviCharts.contDiffAt_log_h hsm (hs x _ hu.2).1.1).comp u
      (hgan x u hu).restrictScalars.contDiffAt

  have hind : ∀ x₁ x₂, ∀ y ∈ ψ.target, ψ.symm y ∈ U x₁ → ψ.symm y ∈ U x₂ → ∀ v,
      levi (φ ∘ fun u => sec x₁ (ψ.symm u)) y v = levi (φ ∘ fun u => sec x₂ (ψ.symm u)) y v := by
    intro x₁ x₂ y hy h₁ h₂ v
    have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (U x₁ ∩ U x₂)) :=
      ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target ((hUo x₁).inter (hUo x₂))
    refine APrimeLeviCharts.levi_log_h_torus hsm (hgan x₁ y ⟨hy, h₁⟩) (hgan x₂ y ⟨hy, h₂⟩) ?_ v
    filter_upwards [hO.mem_nhds ⟨hy, h₁, h₂⟩] with u hu
    have e₁ := hs x₁ _ hu.2.1
    have e₂ := hs x₂ _ hu.2.2
    exact ⟨e₂.1.1, (M.fibre _ e₂.1 _ e₁.1).1 (by rw [e₁.2, e₂.2])⟩
  refine ⟨fun y v => levi (φ ∘ fun u => sec (ψ.symm y) (ψ.symm u)) y v, ?_, ?_⟩
  ·
    intro p hp
    set x₀ := ψ.symm p.1 with hx₀
    have hp₀ : p.1 ∈ ψ.target ∩ ψ.symm ⁻¹' U x₀ := ⟨hp.1, hxU x₀⟩
    have hC : ContinuousOn (fun q : (Fin D.n → ℂ) × (Fin D.n → ℂ) =>
        levi (φ ∘ fun u => sec x₀ (ψ.symm u)) q.1 q.2) ((ψ.target ∩ ψ.symm ⁻¹' U x₀) ×ˢ Set.univ) :=
      continuousOn_levi (hNo x₀) fun u hu => (hgC x₀ u hu).contDiffWithinAt
    have hnhds : (ψ.target ∩ ψ.symm ⁻¹' U x₀) ×ˢ (Set.univ : Set (Fin D.n → ℂ)) ∈ 𝓝 p :=
      prod_mem_nhds ((hNo x₀).mem_nhds hp₀) Filter.univ_mem
    refine ((hC.continuousAt hnhds).congr ?_).continuousWithinAt
    filter_upwards [hnhds] with q hq
    exact (hind _ _ q.1 hq.1.1 (hxU _) hq.1.2 q.2).symm
  ·
    intro z hz hzs w v hv
    obtain ⟨γ, hγ0, hγw, hγev, hγv⟩ := hv
    obtain ⟨W, hWo, hzW, F, hFd, hF⟩ := hP II Ψ K ι Ω E D M ψ hcompat z hz hzs
    set y₀ := ψ (M.proj z) with hy₀
    set x := ψ.symm y₀ with hx
    have hxz : x = M.proj z := ψ.left_inv hzs
    have hy₀N : y₀ ∈ ψ.target ∩ ψ.symm ⁻¹' U x := ⟨ψ.map_source hzs, hxU x⟩

    have hWγ : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ W :=
      hγw.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hWo.mem_nhds hzW)
    obtain ⟨S, hS, hSp⟩ := (hγev.and hWγ).exists_mem
    have hγan : AnalyticAt ℂ γ 0 :=
      DifferentiableOn.analyticAt (fun t ht => (hSp t ht).1.1.differentiableWithinAt) hS
    set β : ℂ → Fin D.n → ℂ := fun t => F (γ t) with hβ
    have hβan : AnalyticAt ℂ β 0 :=
      DifferentiableOn.analyticAt (fun t ht =>
        ((hFd.differentiableAt (hWo.mem_nhds (hSp t ht).2)).comp t (hSp t ht).1.1).differentiableWithinAt) hS
    have hβψ : ∀ t ∈ S, M.proj (γ t) ∈ ψ.source ∧ ψ (M.proj (γ t)) = β t := fun t ht =>
      hF (γ t) ⟨(hSp t ht).2, (hSp t ht).1.2⟩
    have hβ0 : β 0 = y₀ := by
      rw [← (hβψ 0 (mem_of_mem_nhds hS)).2, hγ0]
    have hβv : HasDerivAt β v 0 := by
      refine hγv.congr_of_eventuallyEq ?_
      filter_upwards [hS] with t ht
      exact (hβψ t ht).2.symm

    have hβN : ∀ᶠ t in 𝓝 (0 : ℂ), β t ∈ ψ.target ∩ ψ.symm ⁻¹' U x :=
      hβan.continuousAt.preimage_mem_nhds (by rw [hβ0]; exact (hNo x).mem_nhds hy₀N)
    have hrelC : ∀ᶠ t in 𝓝 (0 : ℂ), (∀ k, ∃ i, sec x (ψ.symm (β t)) ⟨k, i⟩ ≠ 0) ∧
        ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ γ t = torusSmul c (sec x (ψ.symm (β t))) := by
      filter_upwards [hS, hβN] with t ht htN
      have e₁ := hs x _ htN.2
      have hpr : M.proj (γ t) = ψ.symm (β t) := by
        rw [← (hβψ t ht).2, ψ.left_inv (hβψ t ht).1]
      exact ⟨e₁.1.1, (M.fibre _ e₁.1 _ (hSp t ht).1.2).1 (by rw [e₁.2, hpr])⟩

    set L₁ : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0 with hL₁
    have hL0 : L₁ 0 = 0 := map_zero L₁
    have hLt : Tendsto L₁ (𝓝 0) (𝓝 0) := by
      have h := L₁.continuous.tendsto 0
      rwa [hL0] at h
    set e₁ : Fin 1 → ℂ := fun _ => 1 with he₁
    have hLe : L₁ e₁ = 1 := rfl
    have hτ₁ : AnalyticAt ℂ (γ ∘ L₁) 0 := hγan.comp_of_eq (L₁.analyticAt 0) hL0
    have hβL : AnalyticAt ℂ (β ∘ L₁) 0 := hβan.comp_of_eq (L₁.analyticAt 0) hL0
    have hβL0 : (β ∘ L₁) 0 = y₀ := by simp [hL0, hβ0]
    have hτ₂ : AnalyticAt ℂ ((fun u => sec x (ψ.symm u)) ∘ (β ∘ L₁)) 0 :=
      (hgan x y₀ hy₀N).comp_of_eq hβL hβL0

    have hγD : HasFDerivAt (γ ∘ L₁) ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).comp L₁) 0 := by
      have h := hγw.hasFDerivAt
      rw [← hL0] at h
      exact h.comp 0 L₁.hasFDerivAt
    have s1 := levi_comp (φ := φ) e₁ hτ₁
      (by simp only [Function.comp_apply, hL0, hγ0]; exact APrimeLeviCharts.contDiffAt_log_h hsm hz.1)
    rw [hγD.fderiv] at s1
    simp only [Function.comp_apply, hL0, hγ0, ContinuousLinearMap.coe_comp', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, hLe, one_smul] at s1

    have hβD : HasFDerivAt (β ∘ L₁) ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).comp L₁) 0 := by
      have h := hβv.hasFDerivAt
      rw [← hL0] at h
      exact h.comp 0 L₁.hasFDerivAt
    have s3 := levi_comp (φ := φ ∘ fun u => sec x (ψ.symm u)) e₁ hβL (by rw [hβL0]; exact hgC x y₀ hy₀N)
    rw [hβD.fderiv, hβL0] at s3
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, hLe, one_smul] at s3

    have s2 := APrimeLeviCharts.levi_log_h_torus hsm hτ₁ hτ₂ (hLt.eventually hrelC) e₁
    rw [← s1]
    exact s2.trans s3
end APrimeLeviCharts
end GroundTheory.Heights₂.Heights.NineStatements
