-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingKernelPositiveThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:10:03.931914+00:00
-- url     : https://prove2.me/submissions/23f35571-46d8-4c73-ba54-28a0de33ed2e

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d7.hex_3c.Thm_RefractedLevy2010_Bridges_positiveScaleShiftLaplace
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous
import Theorems.hex_9f.hex_a0.Thm_RefractedLevy2010_Bridges_negativeTailHazardIdentification
import Theorems.hex_6a.hex_63.Thm_RefractedLevy2010_Bridges_negativeTailHazardLocalContinuity
import Theorems.hex_88.hex_7e.Thm_RefractedLevy2010_Bridges_negativeHazardKernelMajorant
import Theorems.hex_55.hex_77.Thm_RefractedLevy2010_Bridges_negativeTailScaleKernelLaplaceWithProduct
import Theorems.hex_b7.hex_0b.Thm_RefractedLevy2010_Bridges_negativeTailExponentDifference
import Theorems.hex_1d.hex_ee.Thm_RefractedLevy2010_Bridges_refractedCreepingTailCoefficient
import Theorems.hex_48.hex_5b.Thm_RefractedLevy2010_Bridges_hazardKernelCompactProduct
import Theorems.hex_b8.hex_d4.Thm_RefractedLevy2010_Bridges_refractedJumpHazardAsSpatialOperator
import Theorems.hex_71.hex_eb.Thm_RefractedLevy2010_Bridges_refractedJumpHazardBelowThreshold
import Theorems.hex_72.hex_cf.Thm_RefractedLevy2010_Bridges_hazardPrimitiveRegularity
import Theorems.hex_92.hex_80.Thm_RefractedLevy2010_Bridges_weightedACTailParts
import Theorems.hex_c4.hex_73.Thm_RefractedLevy2010_Bridges_hazardSpatialParts
import Theorems.hex_b2.hex_7c.Thm_RefractedLevy2010_Bridges_creepingBudgetFromHazardOperator
import Theorems.hex_dd.hex_df.Thm_RefractedLevy2010_Bridges_jumpTailLIntegralToReal

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q r B : ℝ) (hδ : Standing X δ) (hb : 0<b) (hx : 0<x) (hq : 0<q) (hr : 0<r)
    (hrψ : X.ψ r-q=δ*r) (hRay : ∀ θ>B,q<X.ψ θ)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hDen : tailLaplace (deriv W) r b≠0)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hWc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval W a d)
    (hVc : ∀ a d,0≤a → a≤d → AbsolutelyContinuousOnInterval V a d)
    (hConv : ∀ t>0,V t=W t+δ*(V 0*W t+(∫ z in (0:ℝ)..t,deriv V z*W (t-z))))
    (hD : ContinuousOn (fun x => (X.σ^2/2)*deriv W x) (Ioi 0))
    (h0 : (X.σ^2/2)*W 0=0)
    (hDac : X.σ≠0 → ∀ t≥b,AbsolutelyContinuousOnInterval (deriv W) b t)
    (hDdif : X.σ≠0 → ∀ t>0,DifferentiableAt ℝ (deriv W) t)
    (hDC : X.σ≠0 → IntervalIntegrable (fun z => V (x-z)*iteratedDeriv 2 W z) volume b x)
    (hDI : X.σ≠0 → IntegrableOn (fun z => Real.exp (-r*z)*iteratedDeriv 2 W z) (Ioi b)) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      X.σ^2/2*(deriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0) := by
  classical
  let ν := X.ν
  let A (y : ℝ) := (ν (Iio (-y))).toReal
  let k := X.σ^2/2
  let a := X.ψ r/r-k*r
  let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
  let H (z : ℝ) := ∫ y in Ioi (0:ℝ),f z y*A y
  let F (z : ℝ) := Z W q z-a*W z-k*deriv W z
  let E (z : ℝ) := q*W z-a*deriv W z-k*iteratedDeriv 2 W z
  let C := tailLaplace (deriv W) r b
  let w₀ := w W V δ b x 0
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  have hX : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h => (hδ.1.trans (hδ.2 h.1)).not_ge h.2
  obtain ⟨hWm,hMon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,_,_⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hmA : Measurable A := by
    let J := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun _ => (1:ℝ≥0∞))
    have hJ : Measurable J := measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
    have he (y : ℝ) : (∫⁻ z,J (y,z) ∂ν)=ν (Iio (-y)) := by
      change (∫⁻ z,(Iio (-y)).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν)=_
      rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul]
    dsimp only [A]
    simp_rw [← he]
    exact hJ.lintegral_prod_right'.ennreal_toReal
  have hF : ∀ z>0,H z=F z := Bridges.negativeTailHazardIdentification X hX q r B hq.le hr hRay W hW hLip hD h0
  have hQ : q < X.ψ r := by linarith [mul_pos hδ.1 hr]
  have hL : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hQ).1
  have hRW : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi b) := hL.mono_set (Ioi_subset_Ioi hb.le)
  have hRD := (Bridges.scaleDerivativeTailFormula X hX q hq.le W hW b r hb.le hr hRW).1
  have hA := (Bridges.negativeTailExponentDifference X r (r+1) hr (by linarith)).1
  obtain ⟨hRows,_⟩ := Bridges.negativeTailHazardLocalContinuity W A r hr hWm hmA hWn
    (fun _=>ENNReal.toReal_nonneg) hW.1 hMon (hW.2.2.1.mono Ioi_subset_Ici_self) hLip hA
  have hA₂ := (Bridges.negativeTailExponentDifference X r (r+r) hr (by linarith)).1
  obtain ⟨hProd,hHF,_⟩ := Bridges.negativeTailScaleKernelLaplaceWithProduct W A hWm hmA hWn
    (fun _=>ENNReal.toReal_nonneg) hW.1 hMon r r hr hr hL hA₂ hA₂
  have hProd' : Integrable (fun p : ℝ × ℝ=>Real.exp (-r*p.1)*f p.1 p.2*A p.2)
      ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply hProd.mono_measure
    simp_rw [Measure.prod_restrict]
    exact Measure.restrict_mono_set _ (Set.prod_mono (Ioi_subset_Ioi hb.le) Subset.rfl)
  have hTail (y : ℝ) (hy : 0<y) (hby : y≠b) :
      Real.exp (-r*y)*C-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z=>deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*f z y)-Real.exp (-r*b)*f b y := by
    have hC := Bridges.refractedCreepingTailCoefficient X hX δ q r b y hδ.1 hq.le hr hb.le hy.le hby hrψ W hW
    dsimp only at hC
    have hA' : IntegrableOn (fun z=>Real.exp (-r*z)*W (z-y)) (Ioi b) :=
      (Bridges.positiveScaleShiftLaplace W hW.1 r y hy.le hL).1.mono_set (Ioi_subset_Ioi hb.le)
    simp_rw [f,mul_sub,show ∀ z,Real.exp (-r*z)*(Real.exp (-r*y)*W z)=
      Real.exp (-r*y)*(Real.exp (-r*z)*W z) by intro; ring]
    rw [integral_sub (hRW.const_mul _) hA',integral_const_mul,hC]
    have hD₀ := (Bridges.scaleDerivativeTailFormula X hX q hq.le W hW b r hb.le hr hRW).2
    dsimp only [C]
    rw [hD₀]
    unfold tailLaplace
    ring
  have hSpatial : IntegrableOn (fun y=>downDensity W V δ b r x y*A y) (Ioi 0) ∧
      (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y)=
        H x+(if b≤x then δ*(V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z)) else 0) -
        w₀/C*(r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b) := by
    by_cases hbx : b≤x
    · obtain ⟨K,hK⟩ := hLip (b/2) x (by linarith) (by linarith)
      obtain ⟨M,hM,hB⟩ := Bridges.negativeHazardKernelMajorant W hWn hMon hW.1 b x r hb hbx hr K hK
      have hIcv : IntegrableOn (fun z=>deriv V (x-z)) (Ioc b x) := by
        have hC := Bridges.reflectedAbsolutelyContinuous V b x x hbx
          (hVc _ _ (by simp) (by simp [sub_nonneg.mpr hbx]))
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hbx]
        have H := hC.intervalIntegrable_deriv.neg
        convert H using 1
        funext z
        simp [deriv_comp_const_sub V x z]
      have hf : Measurable (Function.uncurry f) :=
        (((measurable_snd.const_mul (-r)).exp.mul (hWm.comp measurable_fst)).sub
          (hWm.comp (measurable_fst.sub measurable_snd)))
      have hProdC := Bridges.hazardKernelCompactProduct f (fun z=>deriv V (x-z)) A
        (fun y=>Real.exp (-r*y)-Real.exp (-(r+1)*y)) b x M hf
        ((measurable_deriv V).comp (measurable_const.sub measurable_id)) hmA (fun _=>ENNReal.toReal_nonneg) hM
        hIcv hA (fun z hz y hy=>hB z (Ioc_subset_Icc_self hz) y hy)
      simpa only [if_pos hbx,w₀,C] using Bridges.refractedJumpHazardAsSpatialOperator W V A δ b r x hb hbx
        (fun _=>ENNReal.toReal_nonneg) hDn hW.1 hV.1 hWc hVc hConv hDen hTail
        (hRows b hb) (hRows x hx) hProd' hProdC
    · simpa only [if_neg hbx,add_zero,w₀,C] using Bridges.refractedJumpHazardBelowThreshold W V A δ b r x
        (le_of_not_ge hbx) hW.1 hV.1 hTail hDen (hRows b hb) (hRows x hx) hProd'
  have hDW := Bridges.jumpTailLIntegralToReal ν hν (downDensity W V δ b r x)
    (fun y hy=>by simp [downDensity,not_le.mpr hy]) hDn hSpatial.1
  rw [hDW]
  obtain ⟨hFa,hFderiv⟩ := Bridges.hazardPrimitiveRegularity W q a k b hb.le hMon hW.2.2.1
    (fun t ht=>hWc b t hb.le ht) (fun hk => hDac (fun hσ => hk (by simp [k,hσ])))
    (fun hk => hDdif (fun hσ => hk (by simp [k,hσ])))
  have hRh : IntegrableOn (fun z=>Real.exp (-r*z)*F z) (Ioi b) := by
    refine (hHF.mono_set (Ioi_subset_Ioi hb.le)).congr_fun ?_ measurableSet_Ioi
    intro z hz
    change Real.exp (-r*z)*H z=Real.exp (-r*z)*F z
    rw [hF z (hb.trans (mem_Ioi.mp hz))]
  have hRDD : IntegrableOn (fun z=>k*(Real.exp (-r*z)*iteratedDeriv 2 W z)) (Ioi b) := by
    by_cases h : X.σ=0
    · simp [k,h]
    · exact (hDI h).const_mul k
  have hRE : IntegrableOn (fun z=>Real.exp (-r*z)*E z) (Ioi b) := by
    simp_rw [E,mul_sub,show ∀ z,Real.exp (-r*z)*(q*W z)=q*(Real.exp (-r*z)*W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(a*deriv W z)=a*(Real.exp (-r*z)*deriv W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(k*iteratedDeriv 2 W z)=k*(Real.exp (-r*z)*iteratedDeriv 2 W z) by intro; ring]
    exact ((hRW.const_mul q).sub (hRD.const_mul a)).sub hRDD
  have hFAe : deriv F =ᵐ[(volume : Measure ℝ).restrict (Ioi b)] E :=
    hFderiv.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioi_subset_Ioi hb.le)))
  have hFE : (fun z=>Real.exp (-r*z)*deriv F z) =ᵐ[(volume : Measure ℝ).restrict (Ioi b)]
      fun z=>Real.exp (-r*z)*E z := hFAe.mono fun z h => congrArg (fun d=>Real.exp (-r*z)*d) h
  have hTR : r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b=
      tailLaplace E r b := by
    rw [hF b hb,show (∫ z in Ioi b,Real.exp (-r*z)*H z)=(∫ z in Ioi b,Real.exp (-r*z)*F z) from
      setIntegral_congr_fun measurableSet_Ioi (fun z hz => by rw [hF z (hb.trans (mem_Ioi.mp hz))]),
      ← Bridges.weightedACTailParts F r b hFa hRh (hRE.congr hFE.symm)]
    exact integral_congr_ae hFE
  have hZ0 (g : ℝ → ℝ) (h : x≤b) :
      IntervalIntegrable (fun z=>V (x-z)*g z) volume b x ∧ (∫ z in b..x,V (x-z)*g z)=0 := by
    have hF' : (fun z=>V (x-z)*g z) =ᵐ[(volume : Measure ℝ).restrict (Ioc x b)] fun _=>0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
      rw [hV.1 _ (sub_neg.mpr hz.1),zero_mul]
    refine ⟨?_,?_⟩
    · rw [intervalIntegrable_iff,uIoc_comm,uIoc_of_le h]
      exact (integrable_const (0:ℝ)).congr hF'.symm
    · rw [intervalIntegral.integral_of_ge h,integral_congr_ae hF']
      simp
  have hVb (hbx : b≤x) : ContinuousOn (fun z=>V (x-z)) (uIcc b x) := by
    refine hV.2.2.1.comp (by fun_prop) ?_
    intro z hz
    rw [uIcc_of_le hbx] at hz
    exact mem_Ici.mpr (sub_nonneg.mpr hz.2)
  have hWint : IntervalIntegrable (fun z=>V (x-z)*W z) volume b x := by
    by_cases hbx : b≤x
    · exact hMon.intervalIntegrable.continuousOn_mul (hVb hbx)
    · exact (hZ0 W (le_of_not_ge hbx)).1
  have hDint : IntervalIntegrable (fun z=>V (x-z)*deriv W z) volume b x := by
    by_cases hbx : b≤x
    · exact (hWc b x hb.le hbx).intervalIntegrable_deriv.continuousOn_mul (hVb hbx)
    · exact (hZ0 (deriv W) (le_of_not_ge hbx)).1
  have hDDint : IntervalIntegrable (fun z=>k*(V (x-z)*iteratedDeriv 2 W z)) volume b x := by
    by_cases h : X.σ=0
    · simp [k,h]
    · exact (hDC h).const_mul k
  have hOp : (if b≤x then δ*(V 0*H x-V (x-b)*H b+(∫ z in b..x,deriv V (x-z)*H z)) else 0) =
      δ*(∫ z in b..x,V (x-z)*E z) := by
    by_cases hbx : b≤x
    · rw [if_pos hbx,hF x hx,hF b hb,intervalIntegral.integral_congr (g := fun z=>deriv V (x-z)*F z)
        (fun z hz => by
          rw [uIcc_of_le hbx] at hz
          rw [hF z (hb.trans_le hz.1)]),← Bridges.hazardSpatialParts V F b x hbx (hFa x hbx)
          (hVc _ _ le_rfl (sub_nonneg.mpr hbx))]
      congr 1
      rw [intervalIntegral.integral_of_le hbx,intervalIntegral.integral_of_le hbx]
      apply integral_congr_ae
      have H' := hFderiv.filter_mono (ae_mono (Measure.restrict_mono_set _ (fun z hz => hb.trans hz.1 :
        Ioc b x ⊆ Ioi (0:ℝ))))
      exact H'.mono fun z hz=>congrArg (fun d=>V (x-z)*d) hz
    · rw [if_neg hbx,(hZ0 E (le_of_not_ge hbx)).2,mul_zero]
  have hUse : (∫ y in Ioi (0:ℝ),downDensity W V δ b r x y*A y)=
      F x+δ*(∫ z in b..x,V (x-z)*E z)-w₀/C*tailLaplace E r b := by
    rw [hSpatial.2,hOp,hTR,hF x hx]
  exact Bridges.creepingBudgetFromHazardOperator W V q δ b r x a k _ hDen hWint hDint hDDint
    hRW hRD hRDD hUse
