-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_laplace_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T17:14:48.60519+00:00
-- url     : https://prove2.me/submissions/dce89bc9-0a2c-4564-a1fd-46278e766540

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

private theorem measurable_kernel (θ : Time) : Measurable (expNegMass θ) := by
  have h : Measurable (fun z : Mass => ENNReal.ofReal (Real.exp (-((θ : ℝ)*z.toReal)))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp ((measurable_const.mul ENNReal.measurable_toReal).neg))
  exact (measurable_const.piecewise (measurableSet_singleton (⊤ : Mass)) h)

private theorem kernel_add (θ : Time) (a b : Mass) :
    expNegMass θ (a+b) = expNegMass θ a * expNegMass θ b := by
  by_cases ha : a = ⊤
  · simp [ha, expNegMass]
  by_cases hb : b = ⊤
  · simp [hb, expNegMass]
  rw [expNegMass, if_neg (ENNReal.add_ne_top.mpr ⟨ha,hb⟩),
    expNegMass, if_neg ha, expNegMass, if_neg hb, ENNReal.toReal_add ha hb,
    mul_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (t θ x y : Time) :
    laplace Y (x+y) t θ = laplace Y x t θ * laplace Y y t θ := by
  letI := Y.probability x
  letI := Y.probability y
  have hK := measurable_kernel θ
  have hm := Y.measurable_coordinate t
  have hP : Measurable (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) :=
    (hm.comp measurable_fst).add (hm.comp measurable_snd)
  unfold laplace
  rw [← lintegral_map hK hm]
  change (∫⁻ z, expNegMass θ z ∂transition Y t (x+y)) = _
  rw [hB t x y, lintegral_map hK hP]
  simp only [kernel_add]
  exact lintegral_prod_mul ((hK.comp hm).aemeasurable) ((hK.comp hm).aemeasurable)
