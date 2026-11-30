-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledLaplaceExponentScalingBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:57.817799+00:00
-- url     : https://prove2.me/submissions/5e6083d3-9b0d-48fc-8711-0ddba330b7bb

import Theorems.hex_af.hex_31.Thm_Kyprianou_Ch05_positiveLevyDeficitIntegrable
import Theorems.hex_5f.hex_d4.Thm_Kyprianou_Ch05_exponentialDeficitScalingUpperV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- The unkilled Laplace exponent is monotone and has at most linear scale ratios. -/
theorem solution (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) :
    MonotoneOn Phi (Ioi 0) ∧
      ∀ a x, 1 ≤ a → 0 < x → Phi (a*x) ≤ a*Phi x := by
  constructor
  · intro x hx y hy hxy
    have hI := integral_mono_ae (positiveLevyDeficitIntegrable Pi h.2.2.2.1 x hx)
      (positiveLevyDeficitIntegrable Pi h.2.2.2.1 y hy) (μ := Pi.restrict (Ioi 0)) ?_
    · rw [h.2.2.2.2 x hx.le,h.2.2.2.2 y hy.le]
      linarith [mul_le_mul_of_nonneg_left hxy h.2.1]
    · filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with z hz
      apply sub_le_sub_left
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hxy) (show 0 < z from hz).le)
  · intro a x ha hx
    have ha' := zero_lt_one.trans_le ha
    have hI := integral_mono_ae
      (positiveLevyDeficitIntegrable Pi h.2.2.2.1 (a*x) (mul_pos ha' hx))
      ((positiveLevyDeficitIntegrable Pi h.2.2.2.1 x hx).const_mul a)
      (μ := Pi.restrict (Ioi 0)) (Eventually.of_forall fun z => by
        dsimp only
        rw [neg_mul, mul_assoc, ← neg_mul]
        simpa only [neg_mul] using Kyprianou.Ch05.exponentialDeficitScalingUpperV1 a (x*z) ha)
    rw [integral_const_mul] at hI
    rw [h.2.2.2.2 (a*x) (mul_pos ha' hx).le,h.2.2.2.2 x hx.le]
    nlinarith
