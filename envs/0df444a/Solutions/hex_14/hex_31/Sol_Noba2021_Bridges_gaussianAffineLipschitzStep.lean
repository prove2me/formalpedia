-- Prove2me | solution 1 for Noba2021.Bridges.gaussianAffineLipschitzStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:23:46.932666+00:00
-- url     : https://prove2.me/submissions/04161497-5e50-428a-9f51-5067f414653c

import Theorems.hex_a5.hex_58.Thm_Noba2021_Bridges_gaussianDriftAffineKernel
import Theorems.hex_56.hex_79.Thm_Noba2021_Bridges_driftGaussianUniformStep
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (v : ℝ≥0) (b C E : ℝ) (hC : 0≤C) (hE : 0≤E)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (he : ∀ x, |e x|≤E)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2|≤C*|y|^3)
    (t : ℝ≥0) :
    let N := gaussianReal 0 v
    let G := gaussianReal (b*(t:ℝ)) (t*v)
    let T := (t:ℝ)
    let c₁ := ∫ z, |z| ∂N
    let c₃ := ∫ z, |z|^3 ∂N
    Integrable (fun z : ℝ => z) G ∧ (∫ z, |z| ∂G)≤|b*T|+(Real.sqrt T)*c₁ ∧
    ∀ x, Integrable (fun z => w (x+z)) G ∧
      |(∫ z, w (x+z) ∂G)-w x-T*(b*d x+e x/2*(v:ℝ))|≤
        E/2*(b*T)^2+4*C*(|b*T|^3+(Real.sqrt T)^3*c₃) := by
  dsimp only
  let N := gaussianReal 0 v
  let G := gaussianReal (b*(t:ℝ)) (t*v)
  let T := (t:ℝ)
  let s := Real.sqrt T
  let f (z : ℝ) := b*T+s*z
  obtain ⟨h₁,h₂,h₃,hM,hV,hMap⟩ := Noba2021.Bridges.gaussianDriftAffineKernel v b t
  change N.map f=G at hMap
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
  have hI : Integrable f N := (integrable_const _).add (h₁.const_mul _)
  have hG : Integrable (fun z : ℝ => z) G := by
    rw [← hMap]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hf.aemeasurable).mpr hI
  refine ⟨hG,?_,fun x => ?_⟩
  · change (∫ z, |z| ∂G) ≤ _
    rw [← hMap,integral_map hf.aemeasurable measurable_abs.aestronglyMeasurable]
    change (∫ z, |f z| ∂N)≤|b*T|+s*(∫ z, |z| ∂N)
    have H := integral_mono hI.abs ((integrable_const |b*T|).add (h₁.abs.const_mul s))
      (fun z => by
        change |b*T+s*z|≤|b*T|+s*|z|
        exact (abs_add_le ..).trans_eq (by rw [abs_mul s,abs_of_nonneg (Real.sqrt_nonneg _)]))
    change (∫ z, |f z| ∂N)≤∫ z, |b*T|+s*|z| ∂N at H
    have H' := integral_add (f:=fun _ : ℝ => |b*T|) (g:=fun z : ℝ => s*|z|)
      (integrable_const _) (h₁.abs.const_mul _)
    change (∫ z, |b*T|+s*|z| ∂N)=_ at H'
    rwa [H',integral_const,probReal_univ,one_smul,integral_const_mul] at H
  · have H (z : ℝ) : |w (x+z)|≤|w x|+(L:ℝ)*|z| := by
      have hh := hw.norm_sub_le (x+z) x
      simp only [Real.norm_eq_abs,add_sub_cancel_left] at hh
      linarith [abs_sub_abs_le_abs_sub (w (x+z)) (w x)]
    have hk : Integrable (fun z => w (x+z)) G :=
      ((integrable_const |w x|).add (hG.abs.const_mul (L:ℝ))).mono'
        (hw.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (Eventually.of_forall (fun z => by change ‖w (x+z)‖≤_; rw [Real.norm_eq_abs]; exact H z))
    refine ⟨hk,?_⟩
    change |(∫ z, w (x+z) ∂G)-w x-T*(b*d x+e x/2*(v:ℝ))|≤_
    have hm : Measurable (fun z => w (x+z)) := hw.continuous.measurable.comp (measurable_const.add measurable_id)
    rw [← hMap,integral_map hf.aemeasurable hm.aestronglyMeasurable]
    change |(∫ z, w (x+f z) ∂N)-w x-T*(b*d x+e x/2*(v:ℝ))|≤_
    change (∫ z, z^2 ∂N)=(v:ℝ) at hV
    rw [← hV]
    exact Noba2021.Bridges.driftGaussianUniformStep N w d e hw.continuous.measurable
      C E b hC hE he h₁ hM h₂ h₃ hT T t.coe_nonneg x
