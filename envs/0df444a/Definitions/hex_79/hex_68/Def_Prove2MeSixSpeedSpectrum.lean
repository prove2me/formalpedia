-- Prove2me | Definitions.hex_79.hex_68.Def_Prove2MeSixSpeedSpectrum
-- name    : Prove2MeSixSpeedSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:13:28.069966+00:00
-- url     : https://prove2.me/theorems/796865bd-8954-5c5f-b892-0d4afd3f4c0d
-- title:
--   Exact six-speed loneliness spectrum below one sixth — definitions
-- statement:
--   The positive integer speeds are strictly increasing, which labels each set once. The time supremum is over a full closed period. At each time the objective is the least distance to an integer among the moving speeds. A spectrum value requires a speed tuple attaining it.
-- source:
--   Fan and Sun, Amending the Lonely Runner Spectrum Conjecture, six-speed case and Cordella Conjecture 6.2, https://arxiv.org/abs/2306.10417

import Mathlib

namespace Prove2MeSixSpeedSpectrum

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

def Speeds {k : ℕ} (v : Fin k → ℕ) : Prop :=
  StrictMono v ∧ ∀ i, 0 < v i

noncomputable def loneliness {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range (fun i : Fin k => phaseDistance ((v i : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)

def BelowSpectrum (k : ℕ) (x : ℝ) : Prop :=
  x < 1/(k : ℝ) ∧ ∃ v : Fin k → ℕ, Speeds v ∧ loneliness v=x

end Prove2MeSixSpeedSpectrum


