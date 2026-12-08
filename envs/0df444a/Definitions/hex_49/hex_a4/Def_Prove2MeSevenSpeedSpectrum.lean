-- Prove2me | Definitions.hex_49.hex_a4.Def_Prove2MeSevenSpeedSpectrum
-- name    : Prove2MeSevenSpeedSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:37:04.421122+00:00
-- url     : https://prove2.me/theorems/49a4dddf-2c4f-567c-92d0-7d2ef26e88ff
-- title:
--   Exact seven-speed loneliness spectrum below one seventh — definitions
-- statement:
--   The positive integer speeds are strictly increasing, which labels each set once. The time supremum is over a full closed period. At each time the objective is the least distance to an integer among the moving speeds. A spectrum value requires a speed tuple attaining it.
-- source:
--   Fan and Sun, Amending the Lonely Runner Spectrum Conjecture, seven-speed case, https://arxiv.org/abs/2306.10417

import Mathlib

namespace Prove2MeSevenSpeedSpectrum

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

end Prove2MeSevenSpeedSpectrum


