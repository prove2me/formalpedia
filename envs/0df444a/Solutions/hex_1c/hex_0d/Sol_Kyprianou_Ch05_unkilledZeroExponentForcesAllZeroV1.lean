-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledZeroExponentForcesAllZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:03:09.779734+00:00
-- url     : https://prove2.me/submissions/cec07321-d35b-495d-bc73-14e9946dc918

import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Zero Laplace exponent at one positive argument forces a zero path and zero exponent everywhere. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (a : Real) (ha : 0 < a) (hz : Phi a = 0) :
    (∀ᵐ w ∂P, ∀ t : NNReal, Y t w = 0) ∧ ∀ b : Real, 0 ≤ b → Phi b = 0 := by
  have hZ := subordinator_zero_of_unitLaplace P Y hKilled.1.1 hKilled.1.2 a ha
    (fun n => by rw [hLaplaceLaw (n : NNReal) a ha.le,hz,mul_zero,Real.exp_zero])
  refine ⟨hZ,?_⟩
  intro b hb
  have hI : (∫ w, Real.exp (-b*Y 1 w) ∂P) = 1 := by
    calc
      _ = ∫ _ : Omega, (1 : Real) ∂P := by
        apply integral_congr_ae
        filter_upwards [hZ] with w hw
        simp [hw 1]
      _ = 1 := by simp
  rw [hLaplaceLaw 1 b hb] at hI
  have hh := Real.exp_injective (hI.trans Real.exp_zero.symm)
  simpa using hh
