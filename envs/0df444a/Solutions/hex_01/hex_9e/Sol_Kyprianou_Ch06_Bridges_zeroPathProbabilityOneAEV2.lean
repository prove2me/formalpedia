-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.zeroPathProbabilityOneAEV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:13:45.028758+00:00
-- url     : https://prove2.me/submissions/009bd044-28db-4f9b-acfe-4ac01d309953

import Theorems.hex_3a.hex_72.Thm_levy_foundations_eq_of_rightCts_of_continuous_of_eqOn_ratNNReal
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A right-continuous Lévy path event of probability one is an almost
sure zero path, using countably many rational observations. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hz : P {w | ∀ t : NNReal, X t w = 0} = 1) :
    ∀ᵐ w ∂P, ∀ t : NNReal, X t w = 0 := by
  have htime (t : NNReal) : ∀ᵐ w ∂P, X t w = 0 := by
    let A := {w | X t w = 0}
    have hA : MeasurableSet A := measurableSet_eq_fun (hX.1 t) measurable_const
    have hsub : {w | ∀ t : NNReal, X t w = 0} ⊆ A := fun w hw => hw t
    have hle := measure_mono (μ := P) hsub
    rw [hz] at hle
    have heq : P A = 1 := le_antisymm (by simpa using measure_mono (μ := P) (subset_univ A)) hle
    apply ae_iff.mpr
    have h := measure_compl hA (measure_ne_top P A)
    rw [heq,measure_univ,tsub_self] at h
    exact h
  have hr : ∀ᵐ w ∂P, ∀ k n : Nat,
      X ((k : NNReal)/((n+1 : Nat) : NNReal)) w = 0 := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro n
    exact htime _
  filter_upwards [hr,hX.2.2.2.2] with w hw hc
  have h := levy_foundations_eq_of_rightCts_of_continuous_of_eqOn_ratNNReal
    (fun t => (hc t).1) (continuous_const (y := (0 : Real))) hw
  exact fun t => congrFun h t
