-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.first_moment_laplace_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:54:36.982551+00:00
-- url     : https://prove2.me/submissions/3bf9be82-ef5e-442a-969f-7266556346b7

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZn : ∀ w, 0 ≤ Z w) (hZi : Integrable Z P)
    (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun θ : ℝ => ∫ w, Real.exp (-θ * Z w) ∂P)
      (-(∫ w, Z w * Real.exp (-q * Z w) ∂P)) q := by
  let f := fun (a : ℝ) (w : Ω) => Real.exp (-a * Z w)
  let D := fun (a : ℝ) (w : Ω) => -(Z w * Real.exp (-a * Z w))
  let S := Ioo (q/2) (q+1)
  have hfm (a : ℝ) : Measurable (f a) := by dsimp [f]; fun_prop
  have hDm (a : ℝ) : Measurable (D a) := by dsimp [D]; fun_prop
  have hb (a : ℝ) (ha : 0 ≤ a) (w : Ω) : f a w ≤ 1 := by
    dsimp [f]
    exact Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg ha (hZn w)))
  have hI : Integrable (f q) P := by
    refine (integrable_const (1 : ℝ)).mono' (hfm q).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact hb q hq.le w
  have hdb (w : Ω) (a : ℝ) (ha : a ∈ S) : ‖D a w‖ ≤ Z w := by
    change q/2 < a ∧ a < q+1 at ha
    have ha' : 0 ≤ a := (half_pos hq).le.trans ha.1.le
    rw [Real.norm_eq_abs,show D a w = -(Z w * f a w) from rfl,abs_neg,
      abs_of_nonneg (mul_nonneg (hZn w) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (hZn w) (hb a ha' w)
  have hder (w : Ω) (a : ℝ) (_ : a ∈ S) : HasDerivAt (fun r => f r w) (D a w) a := by
    have hd := (((hasDerivAt_id a).neg).mul_const (Z w)).exp
    have he : Real.exp (-a * Z w) * (-1 * Z w) = D a w := by dsimp [D]; ring
    rw [← he]
    simpa only [f,id_eq,Pi.neg_apply] using hd
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := D) (bound := Z) (Ioo_mem_nhds (by linarith : q/2 < q) (by linarith : q < q+1))
    (Eventually.of_forall fun a => (hfm a).aestronglyMeasurable) hI (hDm q).aestronglyMeasurable
    (Eventually.of_forall hdb) hZi (Eventually.of_forall hder)
  simpa only [f,D,integral_neg] using H.2
