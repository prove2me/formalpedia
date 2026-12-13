-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveScaleZLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:40:56.759108+00:00
-- url     : https://prove2.me/submissions/7ef42950-a0c7-4d61-a328-5c788796a76f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal
noncomputable section

theorem solution (W : ℝ → ℝ) (hWm : Measurable W) (hWn : ∀ x,0≤W x)
    (hWl : ∀ a>0, IntegrableOn W (Ioc 0 a))
    (q θ : ℝ) (hθ : 0<θ)
    (hI : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-θ*x)*Z W q x) (Ioi 0) ∧
    tailLaplace (Z W q) θ 0 = 1/θ+q/θ*tailLaplace W θ 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let E (x : ℝ) := Real.exp (-θ*x)
  let L := tailLaplace W θ 0
  let B := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => E p.1*W p.2)
  have hE : Measurable E := (measurable_id.const_mul (-θ)).exp
  have hBm : Measurable B :=
    ((hE.comp measurable_fst).mul (hWm.comp measurable_snd)).indicator (measurableSet_le measurable_snd measurable_fst)
  have hBe (x y : ℝ) : B (x,y) = (Iic x).indicator (fun y => E x*W y) y := rfl
  have hBe' (x y : ℝ) : B (x,y) = (Ici y).indicator (fun x => E x*W y) x := rfl
  have hI' (y : ℝ) (hy : 0 < y) : Integrable (fun x => B (x,y)) μ := by
    simp_rw [hBe']
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    have hEI : Integrable E μ := by
      unfold μ E
      simpa only [neg_mul,IntegrableOn] using (positive_laplace_constant_reference θ hθ).1
    exact (hEI.mul_const (W y)).mono_measure Measure.restrict_le_self
  have hEInt (y : ℝ) (hy : 0<y) :
        (∫ x,B (x,y) ∂μ) = E y * W y/θ := by
    simp_rw [hBe']
    rw [integral_indicator measurableSet_Ici]
    change (∫ x,E x*W y ∂μ.restrict (Ici y))=_
    have hS : μ.restrict (Ici y) = volume.restrict (Ici y) := by
      rw [show μ=(volume : Measure ℝ).restrict (Ioi 0) from rfl,
        Measure.restrict_restrict measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ioi.mpr hy)]
    rw [hS,integral_mul_const,integral_Ici_eq_integral_Ioi]
    change (∫ x in Ioi y, Real.exp ((-θ)*x)) * W y=_
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hθ)]
    dsimp only [E]
    ring
  have hB : Integrable B (μ.prod μ) := by
    apply (integrable_prod_iff' hBm.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun y hy => hI' y hy,?_⟩
    apply (hI.div_const θ).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    change E y*W y/θ=(∫ x,‖B (x,y)‖ ∂μ)
    have hh (x : ℝ) : 0 ≤ B (x,y) := by
      rw [hBe']
      exact indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (hWn _)) _
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hh _)]
    exact (hEInt y hy).symm
  have hRow (x : ℝ) (hx : 0<x) : (∫ y,B (x,y) ∂μ) = E x*(∫ y in (0:ℝ)..x,W y) := by
    simp_rw [hBe]
    rw [integral_indicator measurableSet_Iic]
    change (∫ y,E x*W y ∂μ.restrict (Iic x))=_
    rw [show μ=(volume : Measure ℝ).restrict (Ioi 0) from rfl,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic,integral_const_mul,
      intervalIntegral.integral_of_le hx.le]
  let J (x : ℝ) := ∫ y in (0:ℝ)..x,W y
  have hJ : Integrable (fun x => E x*J x) μ :=
    hB.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => hRow x hx)
  have eJ : (∫ x,E x*J x ∂μ)=L/θ := by
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (hRow x hx).symm),
      integral_integral_swap (f := fun x y => B (x,y)) hB,
      integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hEInt y hy),
      div_eq_mul_inv]
    simp_rw [div_eq_mul_inv,integral_mul_const]
    rfl
  have eZ (x : ℝ) : E x*Z W q x=E x+q*(E x*J x) := by dsimp [Z,J]; ring
  change Integrable (fun x => E x*Z W q x) μ ∧
    (∫ x,E x*Z W q x ∂μ)=_
  simp_rw [eZ]
  have hConst := positive_laplace_constant_reference θ hθ
  have hConstI : Integrable E μ := by
    unfold μ E
    simpa only [neg_mul,IntegrableOn] using hConst.1
  refine ⟨hConstI.add (hJ.const_mul q),?_⟩
  rw [integral_add hConstI (hJ.const_mul q),integral_const_mul,eJ]
  change (∫ x in Ioi (0:ℝ),Real.exp (-θ*x))+q*(L/θ)=_
  simp_rw [← neg_mul] at hConst
  rw [hConst.2]
  dsimp only [L]
  ring
