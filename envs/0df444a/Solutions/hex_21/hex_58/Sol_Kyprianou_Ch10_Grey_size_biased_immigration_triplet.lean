-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.size_biased_immigration_triplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:43:49.994975+00:00
-- url     : https://prove2.me/submissions/6213969c-7ef4-44da-be2d-ca771fdd0c3c

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (sizeBiasedImmigration)

theorem solution (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T) :
    ∃ I : Immigration.Parameters, I.drift = T.gaussianVariance ∧
      I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
      ∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ := by
  let w := fun z : Time => (z : Mass)
  have hw : Measurable w := ENNReal.continuous_coe.measurable
  let ν := T.jumps.withDensity w
  let f := fun z : Time => min (1 : Mass) (w z)
  have hf : Measurable f := measurable_const.min hw
  have hν0 : ν {0} = 0 := by
    rw [show ν = T.jumps.withDensity w from rfl,withDensity_apply _ (measurableSet_singleton _)]
    have h0 : T.jumps.restrict {(0 : Time)} = 0 :=
      Measure.restrict_eq_zero.mpr T.no_zero_atom
    rw [h0,lintegral_zero_measure]
  have hνi : (∫⁻ z, f z ∂ν) < ⊤ := by
    rw [show ν = T.jumps.withDensity w from rfl,lintegral_withDensity_eq_lintegral_mul _ hw hf]
    have hbound (z : Time) : w z * f z ≤ min 1 (w z ^ (2 : ℕ)) +
        (Ici (1 : Time)).indicator w z := by
      by_cases hz : z < 1
      · have hz' : w z ≤ 1 := by change (z : Mass) ≤ (1 : Mass); exact_mod_cast hz.le
        have hz2 : w z ^ (2 : ℕ) ≤ 1 := by simpa using pow_le_pow_left' hz' 2
        calc
          w z * f z = w z ^ (2 : ℕ) := by simp [f,min_eq_right hz',pow_two]
          _ ≤ min 1 (w z ^ (2 : ℕ)) + (Ici (1 : Time)).indicator w z := by
            rw [min_eq_right hz2]
            exact le_add_right le_rfl
      · have hz' : 1 ≤ w z := by change (1 : Mass) ≤ (z : Mass); exact_mod_cast (le_of_not_gt hz)
        rw [indicator_of_mem (show z ∈ Ici (1 : Time) from le_of_not_gt hz),show f z = 1 from min_eq_left hz',mul_one]
        exact le_add_left le_rfl
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_add_left (measurable_const.min (hw.pow_const _)),lintegral_indicator measurableSet_Ici]
    exact ENNReal.add_lt_top.mpr ⟨T.second_order_integrable,hM⟩
  let I : Immigration.Parameters := ⟨T.gaussianVariance,ν,hν0,hνi⟩
  refine ⟨I,rfl,rfl,?_⟩
  intro θ
  have hkernel : Measurable (Immigration.kernel θ) := by
    unfold Immigration.kernel
    fun_prop
  change (T.gaussianVariance : Mass) * (θ : Mass) + (∫⁻ z, Immigration.kernel θ z ∂ν) =
    sizeBiasedImmigration T θ
  rw [show ν = T.jumps.withDensity w from rfl,lintegral_withDensity_eq_lintegral_mul _ hw hkernel]
  simp only [sizeBiasedImmigration,w, Pi.mul_apply]
  congr 1
  exact lintegral_congr (fun z => mul_comm _ _)
