-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialRestrictedPositiveEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:02:21.95278+00:00
-- url     : https://prove2.me/submissions/444a724f-78e5-466c-8cc1-6bee8e57c72f

import Theorems.hex_93.hex_1e.Thm_Kyprianou_Ch05_killedSubordinatorPotentialLattice
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The potential charges neither the negative half-line nor zero under infinite activity, so restriction to strictly positive levels leaves it unchanged. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) = U 0 := by
  have hneg : U 0 (Iio (0 : ℝ)) = 0 := by
    rw [(hPotential 0 le_rfl).2 _ measurableSet_Iio]
    have hnonneg : ∀ᵐ w ∂P, ∀ t : NNReal, 0 ≤ Y t w := by
      filter_upwards [hKilled.1.2] with w hw t
      simpa [congrFun hKilled.1.1.start_zero w] using hw (bot_le : (0 : NNReal) ≤ t)
    have hz (t : ℝ) : P {w | (t.toNNReal : WithTop NNReal) < death w ∧
        Y t.toNNReal w ∈ Iio (0 : ℝ)} = 0 := by
      apply measure_mono_null _ (ae_iff.mp hnonneg)
      intro w hw hall
      exact not_le.mpr hw.2 (hall t.toNNReal)
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro t
    change ENNReal.ofReal (Real.exp (-0*t)) * P {w | (t.toNNReal : WithTop NNReal) < death w ∧ Y t.toNNReal w ∈ Iio 0} = 0
    rw [hz t,mul_zero]
  have hzero := (killedSubordinatorPotentialLattice P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hPotential).1 hInfinite 0 le_rfl 0
  apply Measure.restrict_eq_self_of_ae_mem
  have hn : ∀ᵐ x ∂U 0, x ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.mp hneg
  have hz : ∀ᵐ x ∂U 0, x ≠ 0 := ae_iff.mpr (by simpa using hzero)
  filter_upwards [hn,hz] with x hn hz
  exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
