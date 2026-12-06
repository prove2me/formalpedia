-- Prove2me | solution 1 for Kyprianou.Ch09.sourceBVPositiveDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:39:23.714376+00:00
-- url     : https://prove2.me/submissions/8d50b46d-134c-4089-9708-c32d09d951cf

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_51.hex_c0.Thm_Kyprianou_Ch09_Games_sourceModelRealLevyV1
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Theorems.hex_97.hex_39.Thm_Kyprianou_Ch09_driftToInfinityOfPositiveSpeedV1
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hm : Integrable (S 1) P) (hp : (∫ ω, S 1 ω ∂P) < d) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X t ω) atTop atTop) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => X n ω) atTop atTop) := by
  have hA := Games.sourceModelRealLevyV1 P F X hX
  have hE : X 1 =ᵐ[P] fun w => d - S 1 w := by
    filter_upwards [hBV.2.2.2.1] with w hw
    simpa using hw 1
  have hi : Integrable (X 1) P :=
    ((integrable_const (μ := P) d).sub hm).congr hE.symm
  have hμ : 0 < ∫ w, X 1 w ∂P := by
    rw [integral_congr_ae hE, integral_sub (integrable_const d) hm]
    simpa [measureReal_def, sub_pos] using hp
  have hSpeed := Kyprianou.Ch07.finiteMeanContinuousTimeLevyStrongLaw P X hA
    (by simpa only [Real.norm_eq_abs] using hi.norm)
  have hDrift : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X t ω) atTop atTop := by
    filter_upwards [hSpeed] with w hw
    exact driftToInfinityOfPositiveSpeedV1 (fun t => X t w) _ hμ hw
  refine ⟨hDrift,?_⟩
  filter_upwards [hDrift] with w hw
  exact hw.comp tendsto_natCast_atTop_atTop
