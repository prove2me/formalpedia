-- Prove2me | solution 1 for QuantumMoment.mixed_state_wigner_positivity
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:48:22.318481+00:00
-- url     : https://prove2.me/submissions/b75043d7-b7f9-432e-9b5c-d4120df4c36d

import Mathlib
import Definitions.hex_ff.hex_90.Def_QuantumMoment_Framework

set_option autoImplicit false
open QuantumMoment MeasureTheory

private noncomputable def model : Framework where
  Wavefunction := Unit
  MixedState := Unit
  wigner := fun _ _ => -1
  wignerMixed := fun _ _ => -1
  IsGaussian := fun _ => True
  pureToMixed := id
  InConvexHullGaussians := fun _ => True
  hasGaussian := ⟨(), trivial⟩
  hasMixed := ⟨()⟩
  gaussian_in_hull := fun _ _ => trivial

theorem solution : ¬ (∀ (F : Framework),
    ∀ ρ : F.MixedState, (∀ x p, 0 ≤ F.wignerMixed ρ (x, p)) ↔ F.InConvexHullGaussians ρ) := by
  intro claim
  have h := (claim model ()).mpr trivial 0 0
  change (0 : ℝ) ≤ -1 at h
  norm_num at h
