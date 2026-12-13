-- Prove2me | solution 1 for KLP2012.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:52:58.745594+00:00
-- url     : https://prove2.me/submissions/c5db8c8b-cbc3-4317-8084-006897531e3f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_76.hex_7c.Thm_RefractedLevy2010_Bridges_shiftedScaleOrigin
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_27.hex_99.Thm_KLP2012_Bridges_zeroThresholdValue
import Theorems.hex_28.hex_8b.Thm_KLP2012_Bridges_refractionValueCausalProfile
import Theorems.hex_a2.hex_45.Thm_KLP2012_Bridges_causalClippedSmoothness
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Kyprianou.Ch08
open scoped ContDiff
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (hb : IsGreatest (bMinimizers Wtilde W q δ φ) (bStar Wtilde W q δ φ)) :
    SufficientlySmooth X (refractionValue Wtilde W q δ φ
      (bStar Wtilde W q δ φ)) := by
  classical
  let b := bStar Wtilde W q δ φ
  let H := hFunction Wtilde W q δ φ b
  obtain ⟨hDom,hDom',hOrd⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hpPhi : Phi X.ψ q=p := hp.csSup_eq
  have hφPhi : Phi (fun θ=>X.ψ θ-δ*θ) q=φ := hφ.csSup_eq
  have hOrd' := hOrd hq
  rw [hpPhi,hφPhi] at hOrd'
  have hφ0 := hOrd'.1.trans hOrd'.2
  obtain ⟨Y,_,hσY,hνY,hψY,_⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  have hVY : IsScaleFunction Y q Wtilde := by
    refine ⟨hWtilde.1,hWtilde.2.1,hWtilde.2.2.1,hWtilde.2.2.2.1,?_⟩
    intro θ hθ hQ
    simpa only [hψY,neg_mul] using hWtilde.2.2.2.2 θ hθ (by simpa only [hψY] using hQ)
  have hrY : Noba2018.Periodic.phi Y q=φ := by
    unfold Noba2018.Periodic.phi
    simp_rw [hψY]
    exact hφ.csSup_eq
  have hYC : CompletelyMonotoneDensity Y := by
    obtain ⟨f,hf,hCM⟩ := hcm
    exact ⟨f,⟨hf.1,hf.2.1,hνY.trans hf.2.2⟩,hCM⟩
  have hrE : Y.ψ φ=q := by rw [hψY];exact hφ.1.2
  have hTail (θ : ℝ) (ht : φ<θ) : q<Y.ψ θ := by
    rw [hψY]
    exact (hDom'.2 θ (hφ0.trans ht).le).1 (hφPhi.symm ▸ ht)
  obtain ⟨_,μ,hμ,_,_⟩ := Noba2018.Periodic.cmScaleMixture Y q hq Wtilde hVY hYC
    (hrY.symm ▸ hφ0) (hrY.symm ▸ hrE) (hrY.symm ▸ hTail)
  letI : IsFiniteMeasure μ := hμ.1
  have hVC : ContDiffOn ℝ ⊤ Wtilde (Ioi 0) := by
    apply Noba2018.Periodic.laplaceMixtureAnalytic μ (deriv Y.ψ φ)⁻¹ φ Wtilde
    intro x hx
    have e := hμ.2.2 x hx
    rw [hrY,div_eq_mul_inv,mul_comm (Real.exp (φ*x))] at e
    exact e
  obtain ⟨⟨F,hF,hEF⟩,hDW,_,_,_,_⟩ := KLP2012.lemma2 X hX q hq W hW hcm p hp
  have hWC : ContDiffOn ℝ ⊤ W (Ioi 0) := by
    have Hexp : ContDiff ℝ ⊤ (fun x=> (deriv X.ψ p)⁻¹*Real.exp (p*x)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    exact (Hexp.contDiffOn.sub hF.1).congr (fun x hx=>hEF x hx)
  have hB0 : 0≤b := hb.1.1
  rcases eq_or_lt_of_le hB0 with hZ|hP
  · have hz : bStar Wtilde W q δ φ=0 := hZ.symm
    rw [hz]
    let P (x : ℝ) := ∫ z in (0:ℝ)..x,Wtilde z
    obtain ⟨_,hVm,_⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape Wtilde
      hWtilde.1 hWtilde.2.1 hWtilde.2.2.1 hWtilde.2.2.2.1
    have hPd (x : ℝ) (hx : 0<x) : HasDerivAt P (Wtilde x) x :=
      intervalIntegral.integral_hasDerivAt_right (hVm.intervalIntegrable (a:=0) (b:=x))
        hVm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
        (hWtilde.2.2.1.continuousAt (Ici_mem_nhds hx))
    have hPc : ContDiffOn ℝ 2 P (Ioi 0) := by
      apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=1) isOpen_Ioi).2
      refine ⟨fun x hx=>(hPd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact (hVC.of_le (by decide : (1:ℕ∞ω)≤⊤)).congr (fun x hx=>(hPd x hx).deriv)
    have hV2 : ContDiffOn ℝ 2 (refractionValue Wtilde W q δ φ 0) (Ioi 0) := by
      have hm : ContDiffOn ℝ 2 (fun _ : ℝ => -δ) (Ioi 0) := contDiffOn_const
      have hp : ContDiffOn ℝ 2 (fun _ : ℝ => δ/φ) (Ioi 0) := contDiffOn_const
      refine ((hm.mul hPc).add (hp.mul (hVC.of_le (by decide : (2:ℕ∞ω)≤⊤)))).congr ?_
      intro x hx
      exact KLP2012.Bridges.zeroThresholdValue X δ x q φ hδ hx hq W Wtilde hW hWtilde hφ
    exact ⟨fun _=>hV2.of_le (by decide),fun _=>hV2⟩
  · have HH := KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha
    have hdH := HH.2.2.2.2.2.2.1 b hP
    have hBmin (x : ℝ) (hx : 0≤x) : H≤hFunction Wtilde W q δ φ x := hb.1.2 x hx
    have hLoc : IsLocalMin (hFunction Wtilde W q δ φ) b := by
      filter_upwards [Ioi_mem_nhds hP] with x hx
      exact hBmin x (mem_Ioi.mp hx).le
    have hFit : deriv W b=H := by
      have Hzero := hLoc.deriv_eq_zero
      rw [hdH] at Hzero
      have Z := (mul_eq_zero.mp Hzero).resolve_left hφ0.ne'
      linarith
    have hH : H≠0 := (hFit ▸ hDW b hP).ne'
    let F_b (t : ℝ) := deriv W (b+t)-H
    have hFB : ContDiffOn ℝ 2 F_b (Ioi (-b)) := by
      have hW3 := hWC.of_le (by decide : (3:ℕ∞ω)≤⊤)
      have hW2 := hW3.deriv_of_isOpen (m:=2) isOpen_Ioi (by decide)
      exact (hW2.comp (contDiff_const.add contDiff_id).contDiffOn
        (fun z hz=>by change 0<b+z; linarith [mem_Ioi.mp hz])).sub contDiffOn_const
    have hf0 : F_b 0=0 := by simp only [F_b,add_zero,hFit,sub_self]
    obtain ⟨_,hVM,hVN⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape Wtilde
      hWtilde.1 hWtilde.2.1 hWtilde.2.2.1 hWtilde.2.2.2.1
    obtain ⟨hC1,hC2⟩ := KLP2012.Bridges.causalClippedSmoothness Wtilde F_b b hP hVM hWtilde.1 hVN
      hWtilde.2.2.1 hFB hf0
    have e (x : ℝ) : refractionValue Wtilde W q δ φ b x =
      W x/H+δ/H*(∫ y in Ioi (0:ℝ),Wtilde y*F_b (max (x-b-y) 0)) :=
      KLP2012.Bridges.refractionValueCausalProfile W Wtilde q δ φ b hP hWtilde.1 hWtilde.2.2.1
        (((hWC.of_le (by decide : (2:ℕ∞ω)≤⊤)).deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)).continuousOn)
        hFit hH x
    have changeC (n : ℕ∞ω) (hn : n≤⊤)
        (hC : ContDiff ℝ n (fun t=>∫ y in Ioi (0:ℝ),Wtilde y*F_b (max (t-y) 0))) :
        ContDiffOn ℝ n (refractionValue Wtilde W q δ φ b) (Ioi 0) := by
      have hp : ContDiffOn ℝ n (fun _ : ℝ => δ/H) (Ioi 0) := contDiffOn_const
      have ht : ContDiff ℝ n (fun x : ℝ => x-b) := contDiff_id.sub contDiff_const
      refine (((hWC.of_le hn).div_const H).add
        (hp.mul ((hC.comp ht).contDiffOn))).congr ?_
      intro x _
      exact e x
    refine ⟨fun _=>changeC 1 (by decide) hC1,fun hu=>changeC 2 (by decide) (hC2 ?_)⟩
    exact (RefractedLevy2010.Bridges.shiftedScaleOrigin X δ q hδ hq.le Wtilde hWtilde).2 hu
