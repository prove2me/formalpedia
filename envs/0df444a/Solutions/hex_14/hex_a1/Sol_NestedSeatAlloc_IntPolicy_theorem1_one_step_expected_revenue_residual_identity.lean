-- Prove2me | solution 1 for NestedSeatAlloc.IntPolicy.theorem1_one_step_expected_revenue_residual_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:16.944458+00:00
-- url     : https://prove2.me/submissions/6d866cbc-d17b-4c0b-aa6d-dfab35fd6840

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Theorems.hex_a5.hex_66.Thm_NestedSeatAlloc_IntPolicy_expRevenue_eq_integral_condRevenue
import Theorems.hex_7b.hex_f8.Thm_revenue_integrable_of_seat_model
import Theorems.hex_62.hex_eb.Thm_condRevenue_three_branch
import Theorems.hex_be.hex_d7.Thm_NestedSeatAlloc_IntPolicy_three_branch_eq_clamped_allocation

set_option autoImplicit false
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (f q : ℕ → ℝ)
    (hM : IsSeatModel P X f) (hq : IsProtectionPolicy q)
    (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : 0 ≤ s) :
    expRevenue P X f q (k + 1) s =
      ∫ v, f (k + 1) * min v (max 0 (s - q k)) +
        expRevenue P X f q k (s - min v (max 0 (s - q k)))
        ∂Measure.map (X (k + 1)) P := by
  letI : IsProbabilityMeasure P := hM.isProb
  have hInt (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun ω => revenue f q (fun i => X i ω) k t) P := by
    have h := revenue_integrable_of_seat_model P X f q hM hq (k - 1) t ht
    simpa only [Nat.sub_add_cancel hk] using h
  have hnonneg : ∀ᵐ v ∂Measure.map (X (k + 1)) P, (0 : ℝ) ≤ v := by
    exact (ae_map_iff (hM.meas (k + 1)).aemeasurable measurableSet_Ici).mpr
      (Filter.Eventually.of_forall (hM.nonneg (k + 1)))
  rw [expRevenue_eq_integral_condRevenue P X f q hM hq k hk s hs]
  apply integral_congr_ae
  filter_upwards [hnonneg] with v hv
  rw [condRevenue_three_branch P X f q k hk (hq k hk) v s hv
    (hInt s hs) (hInt (q k) (hq k hk)) (fun hsy => hInt (s - v) hsy)]
  simpa only [min_comm, max_comm] using
    (three_branch_eq_clamped_allocation (expRevenue P X f q k)
      (q k) (f (k + 1)) v s hv)
