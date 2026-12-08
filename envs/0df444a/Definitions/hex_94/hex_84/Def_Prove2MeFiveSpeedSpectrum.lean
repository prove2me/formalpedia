-- Prove2me | Definitions.hex_94.hex_84.Def_Prove2MeFiveSpeedSpectrum
-- name    : Prove2MeFiveSpeedSpectrum
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:36.643933+00:00
-- url     : https://prove2.me/theorems/9484dff9-1c67-54a3-bc3d-ab98dbdc3455
-- title:
--   Exact five-speed loneliness spectrum below one fifth — definitions
-- statement:
--   The positive integer speeds are strictly increasing, which labels each set once. The time supremum is over a full closed period. At each time the objective is the least distance to an integer among the moving speeds. A spectrum value requires a speed tuple attaining it.
-- source:
--   Kravitz, The Lonely Runner Spectrum, Conjecture 1.2, five moving speeds, https://arxiv.org/abs/1912.06034

import Mathlib

namespace Prove2MeFiveSpeedSpectrum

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

end Prove2MeFiveSpeedSpectrum


