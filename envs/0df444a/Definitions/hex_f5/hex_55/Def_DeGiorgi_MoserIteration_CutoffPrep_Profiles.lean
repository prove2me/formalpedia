-- Prove2me | Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
-- name    : DeGiorgi_MoserIteration_CutoffPrep_Profiles
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T23:34:49.370786+00:00
-- url     : https://prove2.me/theorems/f5558b86-f399-5390-bbbd-ddebccb0a1a6
-- title:
--   Profiles
-- statement:
--   Definitions and structural lemmas for Profiles, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
noncomputable def moserSmoothClip (ε N : ℝ) : ℝ → ℝ :=
  fun t =>
    let σ₀ : ℝ := Real.smoothTransition (t / ε)
    let σ₁ : ℝ := Real.smoothTransition (N + 1 - t)
    t * σ₀ * σ₁ + N * (1 - σ₁)
noncomputable def moserRegPow (ε N p : ℝ) : ℝ → ℝ :=
  fun t => (ε + moserSmoothClip ε N t) ^ (p / 2) - ε ^ (p / 2)
noncomputable def moserRegTestPow (ε N p : ℝ) : ℝ → ℝ :=
  fun t => (ε + moserSmoothClip ε N t) ^ (p - 1) - ε ^ (p - 1)
noncomputable def moserExactLeftTransition (ε : ℝ) : ℝ → ℝ :=
  fun t => Real.smoothTransition (1 + (2 / ε) * t)
noncomputable def moserExactInput (ε N : ℝ) : ℝ → ℝ :=
  fun t =>
    let σL := moserExactLeftTransition ε t
    let σR := Real.smoothTransition (N + 1 - t)
    t * σL * σR + N * (1 - σR)
noncomputable def moserExactRegPow (ε N p : ℝ) : ℝ → ℝ :=
  fun t => (ε + moserExactInput ε N t) ^ (p / 2) - ε ^ (p / 2)
noncomputable def moserExactRegTestPow (ε N p : ℝ) : ℝ → ℝ :=
  fun t => (ε + moserExactInput ε N t) ^ (p - 1) - ε ^ (p - 1)
end DeGiorgi


