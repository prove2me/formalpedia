-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeightedPotentialFromFactorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:31:31.057028+00:00
-- url     : https://prove2.me/submissions/aacecb1c-4bc0-43a1-b125-1e1f995f8b8d

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_eb.hex_dd.Thm_Kyprianou_Ch05_passageWeightedOccupationV1
import Theorems.hex_bb.hex_a0.Thm_Kyprianou_Ch05_passageWeightedFutureFactorV1
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    exponentialFirstPassageMoment P Y death alpha beta x =
      (alpha + Phi beta) * (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) := by
  have hOcc := passageWeightedOccupationV1 P Y death eta d Pi Phi hKilled
    hTriplet hLaplaceLaw alpha beta x ha hb hx U hPotential hc
  let M := exponentialFirstPassageMoment P Y death alpha beta x
  have htail : (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) =
      M / (alpha + Phi beta) := by
    rw [hOcc]
    calc
      _ = ∫ r in Ioi (0 : ℝ), M * Real.exp (-(alpha + Phi beta) * r) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr0 : 0 ≤ r := le_of_lt hr
        dsimp only
        rw [passageWeightedFutureFactorV1 P Y death eta d Pi Phi hKilled
          hTriplet hLaplaceLaw alpha beta x ha hb hx r.toNNReal,
          Real.coe_toNNReal r hr0]
        change Real.exp (-r * (alpha + Phi beta)) * M = _
        rw [show -r * (alpha + Phi beta) = -(alpha + Phi beta) * r by ring, mul_comm]
      _ = M / (alpha + Phi beta) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc)]
        simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, div_eq_mul_inv, one_mul, inv_neg, neg_mul]
  rw [htail]
  change M = (alpha + Phi beta) * (M / (alpha + Phi beta))
  field_simp [ne_of_gt hc]
