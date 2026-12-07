-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:52:54.170804+00:00
-- url     : https://prove2.me/submissions/fc48660c-6d19-4c88-b0d5-3ab1550bbeda

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    (c q : ℝ) (hq : 0 < q) :
    Continuous (fun z : Mass => c * (z.toReal * Real.exp (-(q * z.toReal)))) ∧
    ∃ B : ℝ, ∀ z : Mass, ‖c * (z.toReal * Real.exp (-(q * z.toReal)))‖ ≤ B := by

  let G (z : Mass) := z.toReal * Real.exp (-(q * z.toReal))
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = ⊤
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      let l := nhdsWithin (⊤ : Mass) {⊤}ᶜ
      have hh : Tendsto (fun z : Mass => (z.toNNReal : Mass)) l (nhds ⊤) := by
        have hi : Tendsto id l (nhds (⊤ : Mass)) := nhdsWithin_le_nhds
        refine hi.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ⊤)
        exact (ENNReal.coe_toNNReal hz).symm
      have hR : Tendsto (fun z : Mass => z.toReal) l atTop :=
        NNReal.tendsto_coe_atTop.mpr (ENNReal.tendsto_coe_nhds_top.mp hh)
      have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 q hq).comp hR
      simpa [G, Function.comp_def, neg_mul] using H
    · have h := ENNReal.continuousAt_toReal hz
      exact h.mul (Real.continuous_exp.continuousAt.comp (h.const_mul q).neg)
  have hc : Continuous (fun z : Mass => c * G z) := hG.const_mul c
  refine ⟨hc, ?_⟩
  let K : C(Mass, ℝ) := ⟨_,hc⟩
  refine ⟨‖K‖, fun z => ?_⟩
  exact ContinuousMap.norm_coe_le_norm K z
