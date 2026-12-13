-- Prove2me | solution 1 for KLP2012.Bridges.refractionSpectralProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:14:16.379881+00:00
-- url     : https://prove2.me/submissions/eb23b8b3-ce17-4d98-8f69-6887a5e4aa2b

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_f7.hex_b1.Thm_KLP2012_Bridges_fixedShiftIntegralDerivative
import Theorems.hex_b5.hex_7b.Thm_KLP2012_Bridges_spectralMixedMoment
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (V w : ℝ → ℝ)
    (hVm : Measurable V) (hwm : Measurable w)
    (hV0 : ∀ x<0,V x=0) (hVp : ∀ x≥0,0≤V x) (hVmon : MonotoneOn V (Ici 0))
    (hVc : ContinuousOn V (Ici 0)) (hVd : ContDiffOn ℝ 1 V (Ioi 0))
    (A r δ H B b : ℝ) (hb : 0≤b) (hr : 0<r) (hH : H≠0)
    (hE : ∀ x>0,V x=A*Real.exp (r*x)-(∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ))
    (hw : IntegrableOn w (Ioo (0:ℝ) b))
    (hcoef : r*(B-δ*(∫ y in Ioo (0:ℝ) b, Real.exp (-r*y)*w y))=δ*H*Real.exp (-r*b)) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y
    let G (t : ℝ) := δ*Real.exp (b*t)+(B/H)*t-(δ/H)*(t*J t)
    let u (x : ℝ) := (-δ)*Wbar V (x-b)+(B/H)*V x-(δ/H)*(∫ y in Ioo (0:ℝ) b,w y*V (x-y))
    Measurable G ∧ (∀ x>b,
      IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ ∧
      IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ ∧
      deriv u x=∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ) := by
  intro J G u
  have hJm : Measurable J := by
    have h : StronglyMeasurable (fun p : ℝ×ℝ=>Real.exp (p.2*p.1)*w p.2) := by fun_prop
    exact (h.integral_prod_right' (ν:=volume.restrict (Ioo 0 b))).measurable
  refine ⟨(by dsimp only [G]; fun_prop),?_⟩
  intro x hx
  have hx0 := hb.trans_lt hx
  have hxb := sub_pos.mpr hx
  let M (n : ℕ) (x : ℝ) := ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t) ∂μ
  have hMI (n : ℕ) (x : ℝ) (hx : 0<x) :
      IntegrableOn (fun t=>t^n*Real.exp (-x*t)) (Ioi (0:ℝ)) μ :=
    (laplaceMixtureDerivative μ n x hx).2
  have hV' (z : ℝ) (hz : 0<z) : HasDerivAt V (A*(r*Real.exp (r*z))+M 1 z) z := by
    have he : HasDerivAt (fun y=>Real.exp (r*y)) (r*Real.exp (r*z)) z := by
      simpa only [id_eq,mul_one,mul_comm (Real.exp (r*z)) r] using ((hasDerivAt_id z).const_mul r).exp
    have hM : HasDerivAt (M 0) (-(M 1 z)) z := by simpa only [M,zero_add] using (laplaceMixtureDerivative μ 0 z hz).1
    have h := (he.const_mul A).sub hM
    have HH := h.congr_of_eventuallyEq (show V =ᶠ[𝓝 z] (fun y=>A*Real.exp (r*y)-M 0 y) from by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      simpa only [M,pow_zero,one_mul] using hE y hy)
    simpa only [sub_neg_eq_add] using HH
  have hJI (n : ℕ) := (KLP2012.Bridges.spectralMixedMoment μ w hwm b hw n x hx).1
  have hF (n : ℕ) :
      (fun t=>t^n*(Real.exp (-x*t)*G t)) = fun t=>
        δ*(t^n*Real.exp (-(x-b)*t))+(B/H)*(t^(n+1)*Real.exp (-x*t))-
          (δ/H)*(t^(n+1)*Real.exp (-x*t)*J t) := by
    funext t
    have he : Real.exp (-x*t)*Real.exp (b*t)=Real.exp (-(x-b)*t) := by
      rw [←Real.exp_add]; congr 1; ring
    dsimp only [G]
    simp only [pow_succ]
    linear_combination (δ*t^n)*he
  have hGI (n : ℕ) : IntegrableOn (fun t=>t^n*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ := by
    rw [hF n]
    exact (((hMI n (x-b) hxb).const_mul δ).add ((hMI (n+1) x hx0).const_mul (B/H))).sub ((hJI (n+1)).const_mul (δ/H))
  have hGM : (∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ) =
      δ*M 0 (x-b)+(B/H)*M 1 x-(δ/H)*(∫ t in Ioi (0:ℝ),t*Real.exp (-x*t)*J t ∂μ) := by
    have he := hF 0
    simp only [pow_zero,one_mul,zero_add,pow_one] at he
    rw [he,integral_sub,integral_add,integral_const_mul,integral_const_mul,integral_const_mul]
    · simp only [M,pow_zero,one_mul,pow_one]
    · simpa only [IntegrableOn,pow_zero,one_mul] using (hMI 0 (x-b) hxb).const_mul δ
    · simpa only [IntegrableOn,pow_one] using (hMI 1 x hx0).const_mul (B/H)
    · have h0 : IntegrableOn (fun t=>δ*Real.exp (-(x-b)*t)) (Ioi (0:ℝ)) μ := by
        simpa only [IntegrableOn,pow_zero,one_mul] using (hMI 0 (x-b) hxb).const_mul δ
      have h1 : IntegrableOn (fun t=>(B/H)*(t*Real.exp (-x*t))) (Ioi (0:ℝ)) μ := by
        simpa only [IntegrableOn,pow_one] using (hMI 1 x hx0).const_mul (B/H)
      exact h0.add h1
    · simpa only [pow_one] using (hJI 1).const_mul (δ/H)
  have hDint : HasDerivAt (fun z=>∫ y in Ioo (0:ℝ) b,w y*V (z-y))
      (∫ y in Ioo (0:ℝ) b,w y*deriv V (x-y)) x :=
    KLP2012.Bridges.fixedShiftIntegralDerivative V w hVm hwm hVd b hw x hx hb
  let E := ∫ y in Ioo (0:ℝ) b, Real.exp (-r*y)*w y
  let S := ∫ t in Ioi (0:ℝ),t*Real.exp (-x*t)*J t ∂μ
  have hInt : (∫ y in Ioo (0:ℝ) b,w y*deriv V (x-y)) = A*r*Real.exp (r*x)*E+S := by
    have H1 := KLP2012.Bridges.spectralMixedMoment μ w hwm b hw 1 x hx
    have hE1 : (∫ y in Ioo (0:ℝ) b,w y*M 1 (x-y))=S := by simpa only [M,S,pow_one] using H1.2
    have hW (y : ℝ) (hy : y∈Ioo (0:ℝ) b) :
        w y*deriv V (x-y)=
          (A*r*Real.exp (r*x))*(Real.exp (-r*y)*w y)+w y*M 1 (x-y) := by
      rw [(hV' (x-y) (sub_pos.mpr (hy.2.trans hx))).deriv,
        show r*(x-y)=r*x+(-r*y) by ring,Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hW]
    have hEW : IntegrableOn (fun y=>Real.exp (-r*y)*w y) (Ioo (0:ℝ) b) := by
      apply hw.bdd_mul (c:=1) (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
      simp only [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy.1.le)
    have hMW : IntegrableOn (fun y=>w y*M 1 (x-y)) (Ioo (0:ℝ) b) := by
      -- The positive argument stays in a compact subset, so the Noba moment is continuous there.
      have hC : ContinuousOn (fun y=>M 1 (x-y)) (Icc (0:ℝ) b) := by
        intro y hy
        have hpos : 0<x-y := sub_pos.mpr (hy.2.trans_lt hx)
        have hm : ContinuousAt (M 1) (x-y) := (laplaceMixtureDerivative μ 1 (x-y) hpos).1.continuousAt
        exact (hm.comp (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
      obtain ⟨B',hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
      have hMe : Measurable (M 1) := by
        have h : StronglyMeasurable (fun p : ℝ×ℝ=>p.2^1*Real.exp (-p.1*p.2)) := by fun_prop
        exact (h.integral_prod_right' (ν:=μ.restrict (Ioi 0))).measurable
      apply hw.mul_bdd (c:=B') ((hMe.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
      exact hB' y (Ioo_subset_Icc_self hy)
    rw [integral_add (hEW.const_mul _) hMW,integral_const_mul,hE1]
  obtain ⟨_,hP,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V hV0 hVp hVc hVmon
  have hu : HasDerivAt u
      ((-δ)*V (x-b)+(B/H)*(A*(r*Real.exp (r*x))+M 1 x)-
        (δ/H)*(A*r*Real.exp (r*x)*E+S)) x := by
    have hp : HasDerivAt (fun t=>Wbar V (t-b)) (V (x-b)) x := by
      simpa only [Function.comp_def,id_eq,mul_one] using
        (hP (x-b) hxb.ne').comp x ((hasDerivAt_id x).sub_const b)
    rw [←hInt]
    exact ((hp.const_mul (-δ)).add ((hV' x hx0).const_mul (B/H))).sub (hDint.const_mul (δ/H))
  refine ⟨?_,?_,?_⟩
  · simpa only [pow_zero,one_mul] using hGI 0
  · simpa only [pow_one] using hGI 1
  · have hh : V (x-b)=A*Real.exp (r*(x-b))-M 0 (x-b) := by
      simpa only [M,pow_zero,one_mul] using hE (x-b) hxb
    rw [hu.deriv,hGM,hh]
    change (-δ)*(A*Real.exp (r*(x-b))-M 0 (x-b))+
      B/H*(A*(r*Real.exp (r*x))+M 1 x)-δ/H*(A*r*Real.exp (r*x)*E+S)=_
    rw [show r*(x-b)=r*x+(-r*b) by ring,Real.exp_add]
    change r*(B-δ*E)=δ*H*Real.exp (-r*b) at hcoef
    simp only [S,neg_mul] at hcoef ⊢
    field_simp
    linear_combination A*Real.exp (r*x)*hcoef
