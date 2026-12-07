-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.discounted_reverse_fatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:52:51.539264+00:00
-- url     : https://prove2.me/submissions/682f4d2a-307c-46b1-b694-ce79d0886e57

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : ℕ → Ω → Mass) (A : Ω → Mass) (hZ : ∀ n, Measurable (Z n))
    (hA : ∀ᵐ w ∂P, A w ≤ liminf (fun n => Z n w) atTop) :
    limsup (fun n => ∫⁻ w, Immigration.expNegExtended (Z n w) ∂P) atTop ≤
      ∫⁻ w, Immigration.expNegExtended (A w) ∂P := by
  let g := Immigration.expNegExtended
  have hEq : g = expNegMass 1 := by
    funext z
    by_cases hz : z = ⊤ <;> simp [g,Immigration.expNegExtended,expNegMass,hz]
  have hc : Continuous g := hEq ▸ (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).1
  have hg : Antitone g := by
    intro x y hxy
    by_cases hy : y = ⊤
    · simp [g,Immigration.expNegExtended,hy]
    have hx := ne_top_of_le_ne_top hy hxy
    unfold g Immigration.expNegExtended
    rw [if_neg hy,if_neg hx]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hy hxy)))
  have hb (x : Mass) : g x ≤ 1 := by
    calc
      _ ≤ g 0 := hg zero_le
      _ = _ := by simp [g,Immigration.expNegExtended]
  refine (limsup_lintegral_le (fun _ => (1 : Mass)) (fun n => hc.measurable.comp (hZ n))
    (fun n => Eventually.of_forall fun w => hb (Z n w)) (by simp)).trans ?_
  apply lintegral_mono_ae
  filter_upwards [hA] with w hw
  have H := hg.map_liminf_of_continuousAt (fun n => Z n w) (F := (atTop : Filter ℕ)) hc.continuousAt
  change g (liminf (fun n => Z n w) atTop) = limsup (fun n => g (Z n w)) atTop at H
  change limsup (fun n => g (Z n w)) atTop ≤ g (A w)
  rw [← H]
  exact hg hw
