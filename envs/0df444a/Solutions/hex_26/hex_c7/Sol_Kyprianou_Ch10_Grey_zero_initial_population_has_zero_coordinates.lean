-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.zero_initial_population_has_zero_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:55:50.683009+00:00
-- url     : https://prove2.me/submissions/afaa5aff-924f-418c-a72f-7a4f87c90749

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (t : Time) :
    ∀ᵐ w ∂Y.law 0, Y.process t w = 0 := by
  let P := Y.law 0
  letI : IsProbabilityMeasure P := Y.probability 0
  let g := fun w => expNegMass 1 (Y.process t w)
  have hm : Measurable g := by
    have h : Measurable (expNegMass 1) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    exact h.comp (Y.measurable_coordinate t)
  have hg (w : Ω) : g w ≤ 1 := by
    unfold g expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg (1 : Time)) ENNReal.toReal_nonneg)))
  obtain ⟨u,hu,hL⟩ := hT
  have hI : (∫⁻ w, g w ∂P) = 1 := by
    change laplace Y 0 t 1 = 1
    rw [hL]
    simp [expNegMass]
  have hJ : (∫⁻ w, (1 : Mass) - g w ∂P) = 0 := by
    rw [lintegral_sub hm (hI.trans_ne ENNReal.one_ne_top) (Eventually.of_forall hg),hI]
    simp
  have hh : ∀ᵐ w ∂P, (1 : Mass) - g w = 0 :=
    (lintegral_eq_zero_iff (measurable_const.sub hm)).mp hJ
  filter_upwards [hh] with w hw
  have hg1 : g w = 1 := le_antisymm (hg w) (tsub_eq_zero_iff_le.mp hw)
  have H : Y.process t w ≠ ⊤ := by
    intro he
    simp [g,expNegMass,he] at hg1
  have he := congrArg ENNReal.toReal hg1
  simp only [g,expNegMass,H,if_false,ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_one,NNReal.coe_one,one_mul,Real.exp_eq_one_iff,neg_eq_zero] at he
  exact ((ENNReal.toReal_eq_zero_iff _).mp he).resolve_right H
