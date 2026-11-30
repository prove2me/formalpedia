-- Prove2me | solution 1 for NullConeJT.stationary_action_determines_spin_and_curvature
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:05:34.642127+00:00
-- url     : https://prove2.me/submissions/47f13a35-61db-44a3-90da-7d85189b7014

import Theorems.hex_11.hex_15.Thm_NullConeJT_multiplier_stationarity_implies_constant_curvature
import Theorems.hex_09.hex_79.Thm_NullConeJT_torsion_free_spin_connection_unique
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open MeasureTheory Set Function NullConeJT
open scoped Topology ContDiff

theorem solution (D : Set Point) (openD : IsOpen D) (e0 e1 spin : OneForm)
    (L : ℝ) (radius : 0 < L) (multipliers : Fin 3 → Point → ℝ) (φ : Point → ℝ)
    (boundary : ℝ) (nondegenerate : ∀ p ∈ D, wedge (e0 p) (e1 p) ≠ 0)
    (continuousConstraints : ∀ i, ContinuousOn (fun p => constraints e0 e1 spin L p i) D)
    (integrableDensity : IntegrableOn (density e0 e1 spin L multipliers φ) D)
    (stationary : ∀ (i : Fin 3) (test : Point → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ D →
      HasDerivAt (fun t => action D e0 e1 spin L
        (Function.update multipliers i (fun p => multipliers i p + t * test p)) φ boundary) 0 0) :
    ∀ p ∈ D, scalarCurvature e0 e1 spin p = -2 / L ^ 2 ∧
      ∀ connection : ℝ × ℝ,
        (exterior e0 p + wedge connection (e1 p) = 0 ∧
          exterior e1 p + wedge connection (e0 p) = 0) ↔ connection = spin p := by
  have critical := NullConeJT.multiplier_stationarity_implies_constant_curvature
    D openD e0 e1 spin L radius multipliers φ boundary nondegenerate
    continuousConstraints integrableDensity stationary
  intro p hp
  have result := critical p hp
  have hspin : exterior e0 p + wedge (spin p) (e1 p) = 0 ∧
      exterior e1 p + wedge (spin p) (e0 p) = 0 :=
    ⟨result.1 0, result.1 1⟩
  obtain ⟨unique, _, same⟩ :=
    NullConeJT.torsion_free_spin_connection_unique e0 e1 p (nondegenerate p hp)
  refine ⟨result.2, fun connection => ⟨fun vanishes => ?_, ?_⟩⟩
  · exact (same connection vanishes).trans (same (spin p) hspin).symm
  · rintro rfl
    exact hspin
