-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpGaussianStepCombination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:17:43.9118+00:00
-- url     : https://prove2.me/submissions/826f4f98-9d21-49dd-b3d7-8f34f0e8cf24

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ J : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure J]
    (w G B : ℝ → ℝ) (t ρ E : ℝ) (ht : 0≤t) (hρ : 0≤ρ) (hE : 0≤E)
    (LG : ℝ≥0) (hB : LipschitzWith LG B) (hμ : Integrable (fun y : ℝ => y) μ)
    (hW : ∀ x, Integrable (fun y => w (x+y)) μ)
    (hF : ∀ x, Integrable (fun p : ℝ × ℝ => w (x+p.1+p.2)) (μ.prod J))
    (hG : ∀ x, |(∫ y, w (x+y) ∂μ)-w x-t*G x|≤E)
    (hJ : ∀ y, |(∫ z, w (y+z) ∂J)-w y-t*B y|≤ρ) :
    ∀ x, |(∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod J))-w x-t*(G x+B x)| ≤
      E+ρ+t*(LG:ℝ)*(∫ y, |y| ∂μ) := by
  intro x
  let A (y : ℝ) := ∫ z, w (x+y+z) ∂J
  let K (y : ℝ) := B (x+y)
  have he (y : ℝ) : |K y-B x|≤(LG:ℝ)*|y| := by
    have H := hB.norm_sub_le (x+y) x
    simpa only [Real.norm_eq_abs,add_sub_cancel_left,K] using H
  have hK : Integrable K μ := by
    refine ((integrable_const |B x|).add (hμ.abs.const_mul (LG:ℝ))).mono'
      (hB.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    refine Eventually.of_forall (fun y => ?_)
    change ‖K y‖ ≤ |B x|+(LG:ℝ)*|y|
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (K y) (B x),he y]
  have hA : Integrable A μ := (hF x).integral_prod_left
  have hErr : |(∫ y, A y ∂μ)-(∫ y, w (x+y) ∂μ)-t*(∫ y, K y ∂μ)|≤ρ := by
    have h := norm_integral_le_of_norm_le
      (μ:=μ) (f:=fun y => A y-w (x+y)-t*K y) (integrable_const ρ)
      (Eventually.of_forall (fun y => by rw [Real.norm_eq_abs]; exact hJ (x+y)))
    have e₁ := integral_sub (f := fun y => A y-w (x+y)) (g := fun y => t*K y)
      (hA.sub (hW x)) (hK.const_mul t)
    have e₂ := integral_sub (f := A) (g := fun y => w (x+y)) hA (hW x)
    change (∫ y, A y-w (x+y)-t*K y ∂μ)=
      (∫ y, A y-w (x+y) ∂μ)-∫ y, t*K y ∂μ at e₁
    change (∫ y, A y-w (x+y) ∂μ)=
      (∫ y, A y ∂μ)-∫ y, w (x+y) ∂μ at e₂
    rwa [Real.norm_eq_abs,e₁,e₂,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have hK' : |(∫ y, K y ∂μ)-B x|≤(LG:ℝ)*(∫ y, |y| ∂μ) := by
    have h := norm_integral_le_of_norm_le (f:=fun y => K y-B x)
      (hμ.abs.const_mul (LG:ℝ)) (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using he y))
    rw [Real.norm_eq_abs,integral_const_mul] at h
    have e := integral_sub hK (integrable_const (B x))
    change (∫ y, K y-B x ∂μ)=_ at e
    rwa [e,integral_const,probReal_univ,one_smul] at h
  rw [integral_prod _ (hF x)]
  change |(∫ y, A y ∂μ)-w x-t*(G x+B x)|≤_
  let a := (∫ y, A y ∂μ)-(∫ y, w (x+y) ∂μ)-t*(∫ y, K y ∂μ)
  let b := (∫ y, w (x+y) ∂μ)-w x-t*G x
  let c := t*((∫ y, K y ∂μ)-B x)
  rw [show (∫ y, A y ∂μ)-w x-t*(G x+B x)=a+b+c by unfold a b c; ring]
  have H := abs_add_le (a+b) c
  have I := abs_add_le a b
  have h₃ : |c|≤t*(LG:ℝ)*(∫ y, |y| ∂μ) := by
    unfold c
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hK' ht).trans_eq (by ring)
  exact (H.trans (add_le_add_left I _)).trans
    ((add_le_add (add_le_add hErr (hG x)) h₃).trans_eq (by ring))
