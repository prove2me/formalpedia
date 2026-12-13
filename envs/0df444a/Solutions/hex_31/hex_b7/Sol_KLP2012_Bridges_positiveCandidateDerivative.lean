-- Prove2me | solution 1 for KLP2012.Bridges.positiveCandidateDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:15:39.273315+00:00
-- url     : https://prove2.me/submissions/02f7c897-1c81-425b-8db3-db69cad4dc6b

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_ae.hex_29.Thm_KLP2012_lemma1
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_da.hex_15.Thm_KLP2012_Bridges_zeroThresholdValueGlobal
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_39.hex_28.Thm_KLP2012_lemma5
import Theorems.hex_04.hex_ca.Thm_KLP2012_Bridges_originalDerivativeRefractedConvolution
import Theorems.hex_10.hex_c2.Thm_KLP2012_Bridges_refractionSpectralProfile
import Theorems.hex_d3.hex_c0.Thm_KLP2012_Bridges_refractionSpectralScoreCancellation
import Theorems.hex_0e.hex_fa.Thm_KLP2012_Bridges_refractionSlopeBoundaryComparison
import Theorems.hex_ca.hex_4c.Thm_KLP2012_Bridges_refractionCurvatureAtThreshold
import Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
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
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    0<b → ∀ x>b,deriv (refractionValue Wtilde W q δ φ b) x≤1 := by 
  intro hbP
  let V := Wtilde
  obtain ⟨_,hDom,hOrd⟩ := RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hB := hb.csSup_eq
  have hpP : Phi X.ψ q=p := hp.csSup_eq
  have hφP : Phi (fun θ=>X.ψ θ-δ*θ) q=φ := hφ.csSup_eq
  have hOrd' := hOrd hq
  rw [hpP,hφP] at hOrd'
  have hr0 := hOrd'.1.trans hOrd'.2
  obtain ⟨Y,hPath,hσY,hνY,hψY,hdY⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
  have hVB : Y.BoundedVariation ↔ X.BoundedVariation := by
    unfold SpectrallyNegativeLevy.BoundedVariation
    rw [hσY,hνY]
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hWtilde.1,hWtilde.2.1,hWtilde.2.2.1,hWtilde.2.2.2.1,?_⟩
    intro θ hθ hQ
    simpa only [hψY,neg_mul] using hWtilde.2.2.2.2 θ hθ (by simpa only [hψY] using hQ)
  obtain ⟨f,hf,hcmF⟩ := hcm
  have hYC : CompletelyMonotoneDensity Y := ⟨f,⟨hf.1,hf.2.1,hνY.trans hf.2.2⟩,hcmF⟩
  have hrY : Noba2018.Periodic.phi Y q=φ := by
    unfold Noba2018.Periodic.phi
    simp_rw [hψY]
    exact hφ.csSup_eq
  have hrE : Y.ψ φ=q := by rw [hψY];exact hφ.1.2
  have hTail (θ : ℝ) (ht : φ<θ) : q<Y.ψ θ := by
    rw [hψY]
    exact (hDom.2 θ (hr0.trans ht).le).1 (hφP.symm ▸ ht)
  obtain ⟨_,μ,hμ,_,_⟩ := Noba2018.Periodic.cmScaleMixture Y q hq V hVY hYC
    (hrY.symm ▸ hr0) (hrY.symm ▸ hrE) (hrY.symm ▸ hTail)
  letI : IsFiniteMeasure μ := hμ.1
  have hExp (x : ℝ) (hx:0<x) : V x=(deriv Y.ψ φ)⁻¹*Real.exp (φ*x)-
      (∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ) := by
    have e := hμ.2.2 x hx
    rw [hrY,div_eq_mul_inv,mul_comm (Real.exp (φ*x))] at e
    exact e
  let H := hFunction V W q δ φ b
  let B := 1-δ*W 0
  let w := deriv W
  let v := refractionValue V W q δ φ b
  have hT := KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW V hWtilde p φ hp hφ
    ⟨f,hf,hcmF⟩ a ha
  have hba : b≤a := hB ▸ hT.2.2.1
  have haS : aStar W=a := ha.csSup_eq
  have hbS : bStar V W q δ φ=b := hb.csSup_eq
  have hLoc : IsLocalMin (hFunction V W q δ φ) b := by
    filter_upwards [Ioi_mem_nhds hbP] with t ht
    exact hb.1.2 t (mem_Ioi.mp ht).le
  obtain ⟨⟨F,hF,hEF⟩,hDw,_,_,hdec,_⟩ := KLP2012.lemma2 X hX q hq W hW ⟨f,hf,hcmF⟩ p hp
  have hFit : w b=H := by
    have hZ := hLoc.deriv_eq_zero
    rw [hT.2.2.2.2.2.2.1 b hbP] at hZ
    exact sub_eq_zero.mp (mul_eq_zero.mp hZ |>.resolve_left hr0.ne') |>.symm
  have hH : 0<H := hFit ▸ hDw b hbP
  have hWC : ContDiffOn ℝ ⊤ W (Ioi 0) := by
    have Hexp : ContDiff ℝ ⊤ (fun x : ℝ => (deriv X.ψ p)⁻¹*Real.exp (p*x)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    exact (Hexp.contDiffOn.sub hF.1).congr (fun x hx=>hEF x hx)
  have hVC : ContDiffOn ℝ 1 V (Ioi 0) := by
    apply ContDiffOn.of_le _ (show (1:ℕ∞ω)≤⊤ by decide)
    exact Noba2018.Periodic.laplaceMixtureAnalytic μ (deriv Y.ψ φ)⁻¹ φ V hExp
  have hXN : ¬ (X.BoundedVariation ∧ X.drift≤0) := fun h=>(hδ.1.trans (hδ.2 h.1)).not_ge h.2
  obtain ⟨_,hWM,_⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,_,_⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape V hWtilde.1 hWtilde.2.1 hWtilde.2.2.1 hWtilde.2.2.2.1
  have hwI (t : ℝ) (ht : 0≤t) : IntegrableOn w (Ioc 0 t) := by
    simpa only [w,zero_add] using (RefractedLevy2010.Bridges.scaleDerivativePrimitiveExact X hXN q hq.le W hW 0 t le_rfl ht).1
  have hTail' (r : ℝ) (hr : 0<r) (hq' : q<X.ψ r) :=
    RefractedLevy2010.Bridges.scaleDerivativeTailFormula X hXN q hq.le W hW 0 r le_rfl hr
      (by simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hq').1)
  have hconv := KLP2012.Bridges.originalDerivativeRefractedConvolution X δ q hδ hq.le W V
    hW hWtilde hwI hWM (fun r hr hq'=>by simpa only [mul_zero,Real.exp_zero,one_mul] using hTail' r hr hq')
  have hC (z : ℝ) (hz:b<z) :
      v z=(-δ)*Noba2018.Periodic.Wbar V (z-b)+(B/H)*V z
        -(δ/H)*(∫ y in Ioo (0:ℝ) b,w y*V (z-y)) := by
    have hi (a c : ℝ) (ha : 0≤a) (hc : c≤z) (hac : a≤c) :
        IntervalIntegrable (fun y=>w y*V (z-y)) volume a c := by
      have hcI : ContinuousOn (fun y=>V (z-y)) (Icc a c) :=
        hWtilde.2.2.1.comp (continuous_const.sub continuous_id).continuousOn (fun y hy=>sub_nonneg.mpr (hy.2.trans hc))
      have hWI : IntervalIntegrable w volume a c := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hac]
        exact (hwI c (ha.trans hac)).mono_set (Ioc_subset_Ioc_left ha)
      exact hWI.mul_continuousOn (by simpa only [uIcc_of_le hac] using hcI)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi 0 b le_rfl hz.le hbP.le)
      (hi b z hbP.le le_rfl hz.le)
    have hVeq := hconv z (hbP.trans hz)
    change V z=W z+δ*(W 0*V z+(∫ y in (0:ℝ)..z,w y*V (z-y))) at hVeq
    rw [←hsplit] at hVeq
    unfold v refractionValue Noba2018.Periodic.Wbar
    change -δ*(∫ y in (0:ℝ)..z-b,V y)+(W z+δ*(∫ y in b..z,V (z-y)*w y))/H=_
    simp_rw [mul_comm (V (_-_)) (w _)]
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hbP.le]
    dsimp only [B]
    field_simp [hH.ne']
    linarith [hVeq]
  have hrψ : X.ψ φ-q=δ*φ := by
    have H' := hφ.1.2
    change X.ψ φ-δ*φ=q at H'
    linarith
  have hqT : q<X.ψ φ := by linarith [mul_pos hδ.1 hr0]
  obtain ⟨hTailI,hTailEq⟩ := hTail' φ hr0 hqT
  have hLap : RefractedLevy2010.tailLaplace W φ 0=(δ*φ)⁻¹ := by
    simpa only [RefractedLevy2010.tailLaplace,neg_mul,hrψ] using (hW.2.2.2.2 φ hr0.le hqT).2
  have hT0 : RefractedLevy2010.tailLaplace w φ 0=δ⁻¹-W 0 := by
    rw [show w=deriv W from rfl,hTailEq,hLap,mul_zero,Real.exp_zero,one_mul]
    field_simp [hδ.1.ne',hr0.ne']
  have hSplit : RefractedLevy2010.tailLaplace w φ 0 =
      (∫ y in Ioo (0:ℝ) b,Real.exp (-φ*y)*w y)+RefractedLevy2010.tailLaplace w φ b := by
    unfold RefractedLevy2010.tailLaplace
    rw [←Ioc_union_Ioi_eq_Ioi hbP.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hTailI.mono_set Ioc_subset_Ioi_self) (hTailI.mono_set (Ioi_subset_Ioi hbP.le)),
      integral_Ioc_eq_integral_Ioo]
  have hHform : H=φ*Real.exp (φ*b)*RefractedLevy2010.tailLaplace w φ b := rfl
  have hcoef : φ*(B-δ*(∫ y in Ioo (0:ℝ) b,Real.exp (-φ*y)*w y))=δ*H*Real.exp (-φ*b) := by
    rw [hHform,show δ*(φ*Real.exp (φ*b)*RefractedLevy2010.tailLaplace w φ b)*Real.exp (-φ*b) = δ*φ*RefractedLevy2010.tailLaplace w φ b*(Real.exp (φ*b)*Real.exp (-φ*b)) by ring,←Real.exp_add,show φ*b+(-φ*b)=0 by ring,Real.exp_zero,mul_one]
    rw [hT0] at hSplit
    dsimp only [B]
    field_simp [hδ.1.ne'] at hSplit
    rw [hSplit]
    ring
  let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y
  let G (t : ℝ) := δ*Real.exp (b*t)+(B/H)*t-(δ/H)*(t*J t)
  let g (t : ℝ) := δ/t+B/H-(δ/H)*(∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*(w y-H))
  let u (x : ℝ) := (-δ)*Noba2018.Periodic.Wbar V (x-b)+(B/H)*V x
    -(δ/H)*(∫ y in Ioo (0:ℝ) b,w y*V (x-y))
  have hWI := (hwI b hbP.le).mono_set Ioo_subset_Ioc_self
  have hSpec := KLP2012.Bridges.refractionSpectralProfile μ V w hVm (measurable_deriv W)
    hWtilde.1 hWtilde.2.1 hWtilde.2.2.2.1 hWtilde.2.2.1 hVC
    (deriv Y.ψ φ)⁻¹ φ δ H B b hbP.le hr0 hH.ne' hExp hWI hcoef
  have hBelow (y : ℝ) (hy : y∈Ioo (0:ℝ) b) : H≤w y := by
    rw [←hFit]
    exact (hdec y b hy.1 hy.2 (haS.symm ▸ hba)).le
  have hCancel := KLP2012.Bridges.refractionSpectralScoreCancellation w (measurable_deriv W) b δ B H
    hbP.le hδ.1.le hH hWI hBelow
  have hvd (x : ℝ) (hx : b<x) : deriv v x = ∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ := by
    have e : v =ᶠ[𝓝 x] u := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact hC z hz
    exact e.deriv_eq.trans (hSpec.2 x hx).2.2
  have hReg : ContDiffOn ℝ 1 v (Ioi 0) := by
    have hS : SufficientlySmooth X v := by
      simpa only [v,hbS] using KLP2012.lemma5 X hX δ hδ q hq W hW V hWtilde p φ hp hφ
        ⟨f,hf,hcmF⟩ a ha (by simpa only [hbS] using hb)
    by_cases hBV : X.BoundedVariation
    · exact hS.1 hBV
    · exact (hS.2 hBV).of_le (by decide)
  have hEnds := KLP2012.Bridges.refractionCurvatureAtThreshold W V q δ φ b hbP (hWC.of_le (by decide)) hVm
    hWtilde.1 hWtilde.2.1 hWtilde.2.2.1 hWtilde.2.2.2.1 hFit hH hReg
  have hSlopeNeg : deriv w b≤0 := by
    have hAnt : AntitoneOn w (Ioc 0 b) := by
      intro u hu y hy hyu
      rcases lt_or_eq_of_le hyu with hp'|he
      · exact (hdec u y hu.1 hp' (haS.symm ▸ hy.2.trans hba)).le
      · simp [he]
    have hWd := (hWC.of_le (by decide : (2:ℕ∞ω)≤⊤)).deriv_of_isOpen (m:=1) isOpen_Ioi (by decide)
    have hDiff := (hWd.differentiableOn one_ne_zero b hbP).differentiableAt (Ioi_mem_nhds hbP)
    rw [←hDiff.derivWithin (uniqueDiffOn_Ioc (0:ℝ) b b (show b∈Ioc (0:ℝ) b from ⟨hbP,le_rfl⟩))]
    exact hAnt.derivWithin_nonpos
  have hNeg : ((1+δ*V 0)/H)*deriv w b≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith [mul_nonneg hδ.1.le (hWtilde.2.1 0 le_rfl)]) hH.le) hSlopeNeg
  exact KLP2012.Bridges.refractionSlopeBoundaryComparison μ v G g b _
    hSpec.1 hCancel.1 hCancel.2 (fun x hx=>(hSpec.2 x hx).1)
    (fun x hx=>(hSpec.2 x hx).2.1) hvd hNeg hEnds.1 hEnds.2
