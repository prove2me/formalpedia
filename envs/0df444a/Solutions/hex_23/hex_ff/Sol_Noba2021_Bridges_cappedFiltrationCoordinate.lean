-- Prove2me | solution 1 for Noba2021.Bridges.cappedFiltrationCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:22:46.144731+00:00
-- url     : https://prove2.me/submissions/d37a19c2-b28c-4123-a36c-d79ac946123c

import Theorems.hex_c0.hex_d6.Thm_Kyprianou_Ch08_StorageV2_capped_regulators_coordinate_measurable
import Theorems.hex_4b.hex_17.Thm_Noba2021_Bridges_stoppedCoordinatePathHyp
import Theorems.hex_78.hex_19.Thm_Noba2021_Bridges_reflectionPrefix
import Mathlib.Tactic
open MeasureTheory Set
open Kyprianou.Ch08.StorageV2 Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : Ω → ℝ → ℝ) (a T : ℝ) (hT : 0 ≤ T) (hy : ∀ ω, PathHyp (Y ω) a)
    (hYm : ∀ s ≤ T, Measurable (fun ω => Y ω s)) :
    Measurable (fun ω => Lst (Y ω) a T) ∧ Measurable (fun ω => Rst (Y ω) a T) := by
  let Z : Ω → ℝ → ℝ := fun ω s => Y ω (min s T)
  have hz (ω : Ω) : PathHyp (Z ω) a :=
    Noba2021.Bridges.stoppedCoordinatePathHyp (Y ω) a T (hy ω) hT
  have hm := capped_regulators_coordinate_measurable Z a hz
    (fun s => hYm (min s T) (min_le_right _ _)) T
  have hEq (ω : Ω) :=
    Noba2021.Bridges.reflectionPrefix (Y ω) (Z ω) a T
      (fun s hs => by simp [Z,min_eq_left hs])
  rw [← funext (fun ω => (hEq ω).1), ← funext (fun ω => (hEq ω).2)] at hm
  exact hm
