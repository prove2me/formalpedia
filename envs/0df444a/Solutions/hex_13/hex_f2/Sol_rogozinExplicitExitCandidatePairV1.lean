-- Prove2me | solution 1 for rogozinExplicitExitCandidatePairV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:19:41.615033+00:00
-- url     : https://prove2.me/submissions/aa4166eb-46dd-4eac-9f5e-b05a66eeecf5

import Theorems.hex_92.hex_87.Thm_LanglandsTunnell_integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Ring
import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

private lemma rbBaseBeta (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    IntegrableOn (fun z : ℝ => z ^ (-q) / (1+z)) (Ioi (0:ℝ)) ∧
    (∫ z : ℝ in Ioi 0, z ^ (-q) / (1+z)) = Real.pi / Real.sin (Real.pi*q) := by
  let a : ℂ := (q : ℂ)
  let b : ℂ := ((1-q : ℝ) : ℂ)
  have ha : 0 < a.re := by simpa [a] using hq
  have hb : 0 < b.re := by simpa [b] using sub_pos.mpr hq1
  obtain ⟨hi,hid⟩ :=
    LanglandsTunnell.integrableOn_and_integral_cpow_mul_one_add_cpow_neg_eq_betaIntegral a b ha hb
  let K (z : ℝ) := (z : ℂ) ^ (b-1) * ((1+z : ℝ) : ℂ) ^ (-(a+b))
  have hK (z : ℝ) (hz : 0 < z) : K z = ((z ^ (-q) / (1+z) : ℝ) : ℂ) := by
    have hq' : b - 1 = ((-q : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
    have h1 : -(a+b) = ((-1 : ℝ) : ℂ) := by dsimp [a,b]; push_cast; ring
    dsimp [K]
    rw [hq', h1, ← Complex.ofReal_cpow hz.le,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1+z), Real.rpow_neg_one,
      div_eq_mul_inv, Complex.ofReal_mul]
  have hEq : (fun z => Complex.reCLM (K z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z : ℝ => z ^ (-q) / (1+z)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    rw [hK z hz]
    rfl
  refine ⟨(Complex.reCLM.integrable_comp hi).congr hEq, ?_⟩
  rw [← integral_congr_ae hEq, Complex.reCLM.integral_comp_comm hi]
  change Complex.reCLM (∫ z : ℝ in Ioi 0, K z) = _
  rw [show (∫ z : ℝ in Ioi 0, K z) = b.betaIntegral a from hid,
      Complex.betaIntegral_eq_Gamma_mul_div b a hb ha]
  have hba : b+a = 1 := by dsimp [a,b]; push_cast; ring
  rw [hba, Complex.Gamma_one, div_one, mul_comm]
  change ((Complex.Gamma ((q : ℝ) : ℂ)) *
    Complex.Gamma ((1-q : ℝ) : ℂ)).re = _
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, Real.Gamma_mul_Gamma_one_sub]

private noncomputable def rbC (q : ℝ) := Real.sin (Real.pi*q) / Real.pi
private noncomputable def rbG (q d z : ℝ) := z ^ (-q) / (d+z)
private noncomputable def rbK (q d z : ℝ) := rbC q * d ^ q * rbG q d z
private noncomputable def rbD (q p d b z : ℝ) := rbK q d z * (b/(1+z)) ^ p

private lemma rbSinePos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 < Real.sin (Real.pi*q) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq)
    (by simpa using mul_lt_mul_of_pos_left hq1 Real.pi_pos)

private lemma rbCPos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 < rbC q :=
  div_pos (rbSinePos hq hq1) Real.pi_pos

private lemma rbGNonneg {q d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    0 ≤ rbG q d z :=
  div_nonneg (Real.rpow_nonneg hz.le _) (by linarith)

private lemma rbGScale (q : ℝ) {d z : ℝ} (hd : 0 < d) (hz : 0 < z) :
    d * rbG q d (d*z) = d ^ (-q) * rbG q 1 z := by
  dsimp [rbG]
  rw [Real.mul_rpow hd.le hz.le]
  field_simp [hd.ne', show 1+z ≠ 0 by linarith, show d+d*z ≠ 0 by positivity]

private lemma rbGScaleInt (q : ℝ) {d : ℝ} (hd : 0 < d) {S : Set ℝ}
    (hS : MeasurableSet S) (hSp : S ⊆ Ioi 0) :
    (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S, ENNReal.ofReal (rbG q d z)) =
      ENNReal.ofReal (d ^ (-q)) * ∫⁻ z in S, ENNReal.ofReal (rbG q 1 z) := by
  rw [Kyprianou.Ch05.positiveDilationSetLIntegralV1 d hd
    (fun z => ENNReal.ofReal (rbG q d z))
    (by unfold rbG; fun_prop) S hS]
  rw [← lintegral_const_mul _ (by unfold rbG; fun_prop)]
  rw [← lintegral_const_mul _ (by unfold rbG; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hS] with z hz
  rw [← ENNReal.ofReal_mul hd.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _), rbGScale q hd (hSp hz)]

private lemma rbGBeta (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (d : ℝ) (hd : 0 < d) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbG q d z)) =
      ENNReal.ofReal (d ^ (-q) * (Real.pi / Real.sin (Real.pi*q))) := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioi 0 = Ioi 0 := by
    ext u
    simp [hd]
  obtain ⟨hi,hs⟩ := rbBaseBeta q hq hq1
  have hnn : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbG q 1 z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbGNonneg (by norm_num) hz
  have hz := ofReal_integral_eq_lintegral_ofReal hi hnn
  change ENNReal.ofReal (∫ z in Ioi (0:ℝ), rbG q 1 z) =
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbG q 1 z)) at hz
  rw [← he, rbGScaleInt q hd measurableSet_Ioi (Subset.rfl),
    ← hz, show (∫ z in Ioi (0:ℝ), rbG q 1 z) = _ from hs,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]

private lemma rbGInt (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (d : ℝ) (hd : 0 < d) :
    IntegrableOn (rbG q d) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), rbG q d z) = d ^ (-q) * (Real.pi / Real.sin (Real.pi*q)) := by
  have hnn : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbG q d z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbGNonneg hd hz
  have hm : Measurable (rbG q d) := by unfold rbG; fun_prop
  have hv := rbGBeta q hq hq1 d hd
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩, ?_⟩
  · rw [hv]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hv,
      ENNReal.toReal_ofReal (by positivity [rbSinePos hq hq1])]

private lemma rbKNonneg {q d z : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) (hz : 0 < z) : 0 ≤ rbK q d z :=
  mul_nonneg (mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hd.le _))
    (rbGNonneg hd hz)

private lemma rbKScaleInt (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    {d : ℝ} (hd : 0 < d) {S : Set ℝ} (hS : MeasurableSet S) (hSp : S ⊆ Ioi 0) :
    (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S, ENNReal.ofReal (rbK q d z)) =
      ∫⁻ z in S, ENNReal.ofReal (rbK q 1 z) := by
  have hdn : 0 ≤ rbC q * d ^ q := mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hd.le _)
  change (∫⁻ z in (fun u : ℝ => u/d) ⁻¹' S,
      ENNReal.ofReal ((rbC q * d ^ q) * rbG q d z)) =
        ∫⁻ z in S, ENNReal.ofReal ((rbC q * (1:ℝ) ^ q) * rbG q 1 z)
  simp only [Real.one_rpow, mul_one]
  have hL : (fun z : ℝ => ENNReal.ofReal ((rbC q * d ^ q) * rbG q d z)) =
      (fun z : ℝ => ENNReal.ofReal (rbC q * d ^ q) * ENNReal.ofReal (rbG q d z)) :=
    funext (fun _ => ENNReal.ofReal_mul hdn)
  have hR : (fun z : ℝ => ENNReal.ofReal (rbC q * rbG q 1 z)) =
      (fun z : ℝ => ENNReal.ofReal (rbC q) * ENNReal.ofReal (rbG q 1 z)) :=
    funext (fun _ => ENNReal.ofReal_mul (rbCPos hq hq1).le)
  rw [hL, hR, lintegral_const_mul _ (by unfold rbG; fun_prop),
      rbGScaleInt q hd hS hSp, lintegral_const_mul _ (by unfold rbG; fun_prop),
      ← mul_assoc, ← ENNReal.ofReal_mul hdn]
  congr 2
  calc
    (rbC q * d ^ q) * d ^ (-q) = rbC q * (d ^ q * d ^ (-q)) := by ring
    _ = rbC q := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma rbKMass (q d : ℝ) (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbK q d z)) = 1 := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioi 0 = Ioi 0 := by
    ext u
    simp [hd]
  rw [← he, rbKScaleInt q hq hq1 hd measurableSet_Ioi Subset.rfl]
  simp only [rbK, Real.one_rpow, mul_one, ENNReal.ofReal_mul (rbCPos hq hq1).le]
  rw [lintegral_const_mul _ (by unfold rbG; fun_prop),
    rbGBeta q hq hq1 1 (by norm_num), Real.one_rpow, one_mul,
    ← ENNReal.ofReal_mul (rbCPos hq hq1).le, rbC,
    show Real.sin (Real.pi*q) / Real.pi * (Real.pi / Real.sin (Real.pi*q)) = 1 by
      field_simp [(rbSinePos hq hq1).ne', Real.pi_ne_zero],
    ENNReal.ofReal_one]

private lemma rbKFinite (q d : ℝ) (hq : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    IntegrableOn (rbK q d) (Ioi 0) := by
  have h : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbK q d z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    exact rbKNonneg hq hq1 hd hz
  have hm : Measurable (rbK q d) := by unfold rbK rbG; fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h).2 ?_⟩
  rw [rbKMass q d hq hq1 hd]
  exact ENNReal.one_lt_top

private lemma rbPhi (q d y : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) (hy : 0 ≤ y) :
    ENNReal.ofReal (rogozinPhi q (y/d)) =
       ∫⁻ t in Ioc (0:ℝ) y, ENNReal.ofReal (rbK q d t) := by
  have he : (fun u : ℝ => u/d) ⁻¹' Ioc 0 (y/d) = Ioc 0 y := by
    ext u
    simp [hd, div_le_div_iff_of_pos_right hd]
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (y/d)), 0 ≤ rbK q 1 t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact rbKNonneg hq hq1 (by norm_num) ht.1
  have hi := (rbKFinite q 1 hq hq1 (by norm_num)).mono_set
    (show Ioc (0:ℝ) (y/d) ⊆ Ioi 0 from fun _ hx => hx.1)
  rw [← he, rbKScaleInt q hq hq1 hd measurableSet_Ioc (fun _ ht => ht.1),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn]
  unfold rogozinPhi
  rw [if_neg (not_lt.mpr (div_nonneg hy hd.le))]
  simp only [rbK, rbG, Real.one_rpow, mul_one, integral_const_mul, rbC]

private lemma rbPhiNonneg {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    0 ≤ rogozinPhi q u := by
  by_cases hu : u < 0
  · simp [rogozinPhi, hu]
  · rw [rogozinPhi, if_neg hu]
    refine mul_nonneg (rbCPos hq hq1).le (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact rbGNonneg (by norm_num) ht.1

private lemma rbPhiBound {q u : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    rogozinPhi q u ≤ 1 := by
  by_cases hu : u < 0
  · simp [rogozinPhi, hu]
  · apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    rw [ENNReal.ofReal_one, ← div_one u, rbPhi q 1 u hq hq1 (by norm_num) (not_lt.mp hu),
      ← rbKMass q 1 hq hq1 (by norm_num)]
    exact lintegral_mono_set (fun _ ht => ht.1)

private noncomputable def rbCross (q b c z : ℝ) := z ^ (-q) / ((b+z)*(c+z))

private lemma rbCrossInt (q b c : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (hbc : b < c) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbCross q b c z)) =
      ENNReal.ofReal ((b ^ (-q) - c ^ (-q)) *
        (Real.pi / Real.sin (Real.pi*q)) / (c-b)) := by
  have hc : 0 < c := hb.trans hbc
  obtain ⟨hbi, hbis⟩ := rbGInt q hq hq1 b hb
  obtain ⟨hci, hcis⟩ := rbGInt q hq hq1 c hc
  have he : (fun z => (c-b)⁻¹ * (rbG q b z-rbG q c z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
       rbCross q b c := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    change 0 < z at hz
    unfold rbCross rbG
    field_simp [ne_of_gt (sub_pos.mpr hbc),
      show b+z ≠ 0 by linarith, show c+z ≠ 0 by linarith]
    ring
  have hi := (hbi.sub hci).const_mul (c-b)⁻¹
  have hnn : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ rbCross q b c z := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    change 0 < z at hz
    unfold rbCross
    have hbz : 0 < b+z := by linarith
    have hcz : 0 < c+z := by linarith
    exact div_nonneg (Real.rpow_nonneg hz.le _) (mul_pos hbz hcz).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr he) hnn,
    ← integral_congr_ae he, integral_const_mul, integral_sub hbi hci, hbis,hcis]
  congr 1
  ring

private lemma rbDSandwich {p q d b z : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hd : 0 < d) (hb : 0 < b) (hb1 : b ≤ 1) (hz : 0 < z) :
    0 ≤ rbD p q d b z ∧ rbD p q d b z ≤ rbK p d z := by
  have hzp : 0 < 1+z := by linarith
  have hbz : 0 ≤ b/(1+z) := div_nonneg hb.le hzp.le
  have hbz1 : b/(1+z) ≤ 1 := (div_le_one hzp).2 (by linarith)
  have hk := rbKNonneg hp hp1 hd hz
  refine ⟨mul_nonneg hk (Real.rpow_nonneg hbz _), ?_⟩
  unfold rbD
  exact mul_le_of_le_one_right hk (Real.rpow_le_one hbz hbz1 hq.le)

private lemma rbDMeasurable (p q d b : ℝ) : Measurable (rbD p q d b) := by
  unfold rbD rbK rbG
  fun_prop

private lemma rbConvolutionDensity (p q a b t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (ht : 0 < t) :
    (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbK p (1+z) t * rbD q p b a z)) =
       ENNReal.ofReal (rbK p a t * (1-(b/(1+t)) ^ q)) := by
  let d := 1+t
  have hd : 0 < d := by dsimp [d]; linarith
  have hdb : b < d := by dsimp [d]; linarith
  have hdb' : d-b = a+t := by dsimp [d]; linarith
  let c := rbC p * a ^ p * (t ^ (-p)) * (rbC q * b ^ q)
  have hca : 0 ≤ c :=
    mul_nonneg (mul_nonneg (mul_nonneg (rbCPos hp hp1).le (Real.rpow_nonneg ha.le _))
      (Real.rpow_nonneg ht.le _)) (mul_nonneg (rbCPos hq hq1).le (Real.rpow_nonneg hb.le _))
  have hEq (z : ℝ) (hz : 0 < z) :
      rbK p (1+z) t * rbD q p b a z = c * rbCross q b d z := by
    have hzp : 0 < 1+z := by linarith
    have hs : (1+z) ^ p * (a/(1+z)) ^ p = a ^ p := by
      rw [Real.div_rpow ha.le hzp.le]
      field_simp [(Real.rpow_pos_of_pos hzp p).ne']
    calc
      _ = ((1+z) ^ p * (a/(1+z)) ^ p) *
            (rbC p * (t ^ (-p)) * (rbC q * b ^ q) *
              (z ^ (-q) / ((b+z)*(d+z)))) := by
        dsimp [rbK, rbD, rbG, d]
        have hz₁ : b+z ≠ 0 := by linarith
        have hz₂ : 1+z+t ≠ 0 := by linarith
        have hz₃ : 1+t+z ≠ 0 := by linarith
        field_simp
        ring
      _ = c * rbCross q b d z := by rw [hs]; unfold c rbCross; ring
  have hI :
      (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (rbK p (1+z) t * rbD q p b a z)) =
        ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (c * rbCross q b d z) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
    rw [hEq z hz]
  rw [hI]
  simp only [ENNReal.ofReal_mul hca]
  rw [lintegral_const_mul _ (by unfold rbCross; fun_prop), rbCrossInt q b d hq hq1 hb hdb,
    ← ENNReal.ofReal_mul hca]
  congr 1
  have ht' : a+t ≠ 0 := by linarith
  have hsin := (rbSinePos hq hq1).ne'
  have hbp := (Real.rpow_pos_of_pos hb q).ne'
  have hdp := (Real.rpow_pos_of_pos hd q).ne'
  rw [hdb', show (b/(1+t)) ^ q = b ^ q / d ^ q by
    exact Real.div_rpow hb.le hd.le q]
  unfold c rbK rbC rbG
  rw [Real.rpow_neg hb.le, Real.rpow_neg hd.le]
  field_simp


private noncomputable def rbMeasure (p q a b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun t => ENNReal.ofReal (rbD p q a b t))

private lemma rbMeasureSupport (p q a b : ℝ) : rbMeasure p q a b (Iic 0) = 0 := by
  unfold rbMeasure
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic (0:ℝ) ∩ Ioi 0 = ∅ := by
    ext x
    simp
  rw [he, Measure.restrict_empty, lintegral_zero_measure]

private lemma rbMeasureRestrict (p q a b : ℝ) :
    (rbMeasure p q a b).restrict (Ioi 0) = rbMeasure p q a b := by
  ext S hS
  unfold rbMeasure
  rw [Measure.restrict_apply hS, withDensity_apply _ (hS.inter measurableSet_Ioi),
      withDensity_apply _ hS, Measure.restrict_restrict (hS.inter measurableSet_Ioi),
      Measure.restrict_restrict hS, inter_assoc, inter_self]

private lemma rbMeasureMass (p q a b : ℝ) (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) :
    rbMeasure p q a b univ ≤ 1 := by
  unfold rbMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← rbKMass p a hp hp1 ha]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact ENNReal.ofReal_le_ofReal (rbDSandwich hp hp1 hq ha hb hb1 ht).2

private lemma rbMeasureIic (p q a b y : ℝ) :
    rbMeasure p q a b (Iic y) =
      ∫⁻ t in Ioc (0:ℝ) y, ENNReal.ofReal (rbD p q a b t) := by
  unfold rbMeasure
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rw [show Iic y ∩ Ioi (0:ℝ) = Ioc 0 y by ext t; simp [and_comm]]

private lemma rbMeasureFormula (p q a b y : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1) :
    (rbMeasure p q a b (Iic y)).toReal =
      rbC p * a ^ p * b ^ q *
        (∫ t in Ioc (0:ℝ) y, t ^ (-p) * (t+1) ^ (-q) / (t+a)) := by
  rw [rbMeasureIic]
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) y), 0 ≤ rbD p q a b t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact (rbDSandwich hp hp1 hq ha hb hb1 ht.1).1
  rw [← integral_eq_lintegral_of_nonneg_ae hnn (rbDMeasurable p q a b).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have ht' : 0 < 1+t := by linarith [ht.1]
  unfold rbD rbK rbG
  rw [Real.div_rpow hb.le ht'.le, Real.rpow_neg (show 0 ≤ t+1 by linarith) q]
  simp only [div_eq_mul_inv, add_comm 1 t, add_comm a t]
  ring

private lemma rbPhiMeasurable (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    Measurable (rogozinPhi p) := by
  let g (u t : ℝ) : ENNReal := (Ioc 0 u).indicator (fun z => ENNReal.ofReal (rbK p 1 z)) t
  have hg : Measurable (Function.uncurry g) := by
    let S : Set (ℝ × ℝ) := {v | 0 < v.2 ∧ v.2 ≤ v.1}
    have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
    have hM : Measurable (fun v : ℝ × ℝ => ENNReal.ofReal (rbK p 1 v.2)) := by
      unfold rbK rbG
      fun_prop
    convert hM.indicator hS using 1
    funext v
    have e : v ∈ S ↔ v.2 ∈ Ioc 0 v.1 := Iff.rfl
    by_cases hv : v.2 ∈ Ioc 0 v.1
    · simp [Function.uncurry, g, hv, e.mpr hv]
    · have hv' : v ∉ S := fun h => hv (e.mp h)
      simp [Function.uncurry, g, hv, hv']
  have he (u : ℝ) : rogozinPhi p u = (∫⁻ t : ℝ, g u t).toReal := by
    rw [show (∫⁻ t : ℝ, g u t) =
        ∫⁻ t in Ioc (0:ℝ) u, ENNReal.ofReal (rbK p 1 t) from
      lintegral_indicator measurableSet_Ioc _]
    by_cases hu : 0 ≤ u
    · rw [← rbPhi p 1 u hp hp1 (by norm_num) hu, div_one,
        ENNReal.toReal_ofReal (rbPhiNonneg hp hp1)]
    · have hem : Ioc (0:ℝ) u = ∅ := Ioc_eq_empty (not_lt.mpr (le_of_not_ge hu))
      rw [hem, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero,
        rogozinPhi, if_pos (lt_of_not_ge hu)]
  rw [show rogozinPhi p = (fun u => (∫⁻ t : ℝ, g u t ∂volume).toReal) from funext he]
  exact (hg.lintegral_prod_right).ennreal_toReal

private lemma rbUpperEquation (p q a b y : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (hy : 0 ≤ y) :
    (rbMeasure p q a b (Iic y)).toReal = rogozinPhi p (y/a) -
      ∫ z in Ioi (0:ℝ), rogozinPhi p (y/(1+z)) ∂(rbMeasure q p b a) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let ν := volume.restrict (Ioc (0:ℝ) y)
  let L := rbMeasure q p b a
  let K (z : ℝ) := ENNReal.ofReal (rogozinPhi p (y/(1+z)))
  have hkme : Measurable (fun z : ℝ => rogozinPhi p (y/(1+z))) :=
    (rbPhiMeasurable p hp hp1).comp (by fun_prop)
  have hk : Measurable K := hkme.ennreal_ofReal
  have hL : L univ ≤ 1 := rbMeasureMass q p b a hq hq1 hp hb ha (by linarith)
  have hR : rbMeasure p q a b univ ≤ 1 := rbMeasureMass p q a b hp hp1 hq ha hb (by linarith)
  have hKle : (∫⁻ z, K z ∂L) ≤ 1 := calc
    _ ≤ ∫⁻ _ : ℝ, 1 ∂L := by
      apply lintegral_mono
      intro z
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (rbPhiBound hp hp1)
    _ = L univ := by simp
    _ ≤ 1 := hL
  have hKInt :
      (∫ z in Ioi (0:ℝ), rogozinPhi p (y/(1+z)) ∂L) = (∫⁻ z, K z ∂L).toReal := by
    rw [rbMeasureRestrict]
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => rbPhiNonneg hp hp1)) hkme.aestronglyMeasurable
  rw [hKInt]
  have hF (z : ℝ) (hz : 0 < z) : K z =
      ∫⁻ t, ENNReal.ofReal (rbK p (1+z) t) ∂ν :=
    rbPhi _ _ _ hp hp1 (by linarith) hy
  let F (z t : ℝ) := ENNReal.ofReal (rbD q p b a z) * ENNReal.ofReal (rbK p (1+z) t)
  have hFM : Measurable (Function.uncurry F) := by unfold Function.uncurry F rbD rbK rbG; fun_prop
  have hswap : (∫⁻ z, K z ∂L) =
      ∫⁻ t, ENNReal.ofReal (rbK p a t * (1-(b/(1+t)) ^ q)) ∂ν := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (rbD q p b a z) * K z ∂μ := by
        exact lintegral_withDensity_eq_lintegral_mul _ (rbDMeasurable q p b a).ennreal_ofReal hk
      _ = ∫⁻ z, ∫⁻ t, F z t ∂ν ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
        rw [hF z hz, ← lintegral_const_mul _ (by unfold rbK rbG; fun_prop)]
      _ = ∫⁻ t, ∫⁻ z, F z t ∂μ ∂ν := lintegral_lintegral_swap hFM.aemeasurable
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        rw [← rbConvolutionDensity p q a b t hp hp1 hq hq1 ha hb hab ht.1]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
        unfold F
        rw [mul_comm, ← ENNReal.ofReal_mul (rbKNonneg hp hp1 (by linarith [show 0 < z from hz]) ht.1)]
  have hBal : rbMeasure p q a b (Iic y) + (∫⁻ z, K z ∂L) =
      ENNReal.ofReal (rogozinPhi p (y/a)) := by
    rw [rbMeasureIic, hswap, rbPhi p a y hp hp1 ha hy, ← lintegral_add_left
      (show Measurable (fun t => ENNReal.ofReal (rbD p q a b t)) from
        (rbDMeasurable p q a b).ennreal_ofReal)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hb_t : 0 ≤ b/(1+t) := div_nonneg hb.le (by linarith [ht.1])
    have hb_t1 : b/(1+t) ≤ 1 := (div_le_one (by linarith [ht.1])).2 (by linarith [ht.1])
    have hpos : 0 ≤ rbK p a t * (1 - (b/(1+t))^q) :=
      mul_nonneg (rbKNonneg hp hp1 ha ht.1) (sub_nonneg.mpr (Real.rpow_le_one hb_t hb_t1 hq.le))
    rw [← ENNReal.ofReal_add
      (rbDSandwich hp hp1 hq ha hb (by linarith) ht.1).1 hpos]
    congr 1
    unfold rbD
    ring
  have hRne : rbMeasure p q a b (Iic y) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (subset_univ (Iic y))).trans hR)
  have hKne := ne_top_of_le_ne_top ENNReal.one_ne_top hKle
  have e := congrArg ENNReal.toReal hBal
  rw [ENNReal.toReal_add hRne hKne, ENNReal.toReal_ofReal (rbPhiNonneg hp hp1)] at e
  linarith

theorem solution
    (p q : Real) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) :
    let validExitPair : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x : Real, 0 < x → x < 1 →
        R x Set.univ ≤ 1 ∧ L x Set.univ ≤ 1 ∧
        R x (Set.Iic 0) = 0 ∧ L x (Set.Iic 0) = 0
    let eqSystem : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
        ((R x (Set.Iic y)).toReal =
          rogozinPhi (p) (y / (1 - x)) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (p) (y / (1 + z)) ∂(L x)) ∧
        ((L x (Set.Iic y)).toReal =
          rogozinPhi (q) (y / x) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (q) (y / (1 + z)) ∂(R x))
    ∃ r l : Real → Measure Real, validExitPair r l ∧ eqSystem r l ∧
    ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
         (r x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * p) / Real.pi) *
           (1 - x) ^ (p) * x ^ (q) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-p) *
               (t + 1) ^ (-q) /
               (t + 1 - x) ∂volume) ∧
         (l x (Set.Iic y)).toReal =
           (Real.sin (Real.pi * q) / Real.pi) *
           x ^ (q) * (1 - x) ^ (p) *
           (∫ t : Real in Set.Ioc 0 y,
             t ^ (-q) *
               (t + 1) ^ (-p) /
               (t + x) ∂volume) := by
  dsimp only
  refine ⟨(fun x => rbMeasure p q (1-x) x), (fun x => rbMeasure q p x (1-x)),
    ?_, ?_, ?_⟩
  · intro x hx hx1
    have hn : 0 < 1-x := by linarith
    exact ⟨rbMeasureMass p q (1-x) x hp hp1 hq hn hx hx1.le,
      rbMeasureMass q p x (1-x) hq hq1 hp hx hn (by linarith),
      rbMeasureSupport p q (1-x) x, rbMeasureSupport q p x (1-x)⟩
  · intro x y hx hx1 hy
    have hn : 0 < 1-x := by linarith
    exact ⟨rbUpperEquation p q (1-x) x y hp hp1 hq hq1 hn hx (by ring) hy,
      rbUpperEquation q p x (1-x) y hq hq1 hp hp1 hx hn (by ring) hy⟩
  · intro x y hx hx1 _hy
    have hn : 0 < 1-x := by linarith
    constructor
    · have h := rbMeasureFormula p q (1-x) x y hp hp1 hq hn hx hx1.le
      simpa only [rbC, show ∀ t : ℝ, t + (1-x) = t+1-x by intro t; ring] using h
    · exact rbMeasureFormula q p x (1-x) y hq hq1 hp hx hn (by linarith)
