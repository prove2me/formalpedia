-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.affine_reflected_driver_exact_full_future
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:54:27.535232+00:00
-- url     : https://prove2.me/submissions/5f66ad20-ef95-4d28-b2b0-3491b3c4c87e

import Theorems.hex_c5.hex_3d.Thm_Kyprianou_Ch10_LampertiRepair_indep_fun_of_marginal_pullback
import Theorems.hex_6e.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_affine_reflected_whole_levy_future
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D : Type} [MeasurableSpace D] (P : Measure D)
    [IsProbabilityMeasure P] (X : Time → D → ℝ) (hX : ∀ t, Measurable (X t))
    (hInd : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) = P.map (fun w t => X t w))
    (R : Levy.PositiveJumpPaths (ℝ × D))
    (hRL : ∀ x, R.law x = (Measure.dirac x).prod P)
    (hRX : ∀ t w, R.path t w = w.1 - X t w.2) :
    ∀ x a, IndepFun (fun w t => R.path (min t a) w)
      (fun w t => R.path (a+t) w - R.path a w) (R.law x) ∧
      (R.law x).map (fun w t => R.path (a+t) w - R.path a w) =
        (R.law 0).map (fun w t => R.path t w) := by
  intro x a
  letI := R.probability x
  let f (w : D) (t : Time) := x-X (min t a) w
  let g (w : D) (t : Time) := (x-X (a+t) w)-(x-X a w)
  let z (w : D) (t : Time) := -X t w
  have hf : Measurable f := measurable_pi_lambda _ fun t => measurable_const.sub (hX _)
  have hg : Measurable g := measurable_pi_lambda _ fun t =>
    (measurable_const.sub (hX (a+t))).sub (measurable_const.sub (hX a))
  have hz : Measurable z := measurable_pi_lambda _ fun t => (hX t).neg
  have hMarg (y : ℝ) : (R.law y).map Prod.snd = P := by
    rw [hRL,Measure.map_snd_prod,measure_univ,one_smul]
  have hStart (y : ℝ) : ∀ᵐ w ∂R.law y, w.1 = y := by
    rw [hRL]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ r ∂Measure.dirac y, r = y by simp [ae_dirac_eq])
  have ef : (fun w t => R.path (min t a) w) =ᵐ[R.law x] f ∘ Prod.snd := by
    filter_upwards [hStart x] with w hw
    funext t
    simp [f,hRX,hw,Function.comp_def]
  have eg : (fun w t => R.path (a+t) w-R.path a w) =ᵐ[R.law x] g ∘ Prod.snd := by
    filter_upwards [hStart x] with w hw
    funext t
    simp [g,hRX,hw,Function.comp_def]
  have ez : (fun w t => R.path t w) =ᵐ[R.law 0] z ∘ Prod.snd := by
    filter_upwards [hStart 0] with w hw
    funext t
    simp [z,hRX,hw,Function.comp_def]
  obtain ⟨hI,hL⟩ := Kyprianou.Ch10.LampertiRepair.affine_reflected_whole_levy_future P X hX a x (hInd a) (hFuture a)
  constructor
  · have H := Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback (R.law x) P Prod.snd measurable_snd (hMarg x) f g hf hg hI
    exact H.congr ef.symm eg.symm
  · rw [Measure.map_congr eg,Measure.map_congr ez,← Measure.map_map hg measurable_snd,
      ← Measure.map_map hz measurable_snd,hMarg,hMarg]
    exact hL
