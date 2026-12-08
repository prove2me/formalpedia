-- Prove2me | Definitions.hex_8d.hex_4e.Def_Prove2MeNineSpeedTightness
-- name    : Prove2MeNineSpeedTightness
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:26:05.409655+00:00
-- url     : https://prove2.me/theorems/8d4eddcf-1693-5941-afc2-2e6182f899ec
-- title:
--   All primitive equality cases for nine moving lonely runners — definitions
-- statement:
--   The positive integer speeds are strictly increasing, which labels each set once. The time supremum is over a full closed period. At each time the objective is the least distance to an integer among the moving speeds. Primitive means that the only natural common divisor is one.
-- source:
--   Goddyn and Wong, Tight Instances of the Lonely Runner, ten-runner census and unrestricted equality question, https://zenodo.org/records/8275490

import Mathlib

namespace Prove2MeNineSpeedTightness

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

def Speeds {k : ℕ} (v : Fin k → ℕ) : Prop :=
  StrictMono v ∧ ∀ i, 0 < v i

noncomputable def loneliness {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  sSup ((fun t : ℝ => sInf (Set.range (fun i : Fin k => phaseDistance ((v i : ℝ)*t)))) ''
    Set.Icc (0 : ℝ) 1)

def Primitive {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∀ d : ℕ, (∀ i, d ∣ v i) → d=1

def Consecutive {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∀ i, v i=i.val+1

end Prove2MeNineSpeedTightness


