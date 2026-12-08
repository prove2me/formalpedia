-- Prove2me | Definitions.hex_11.hex_a8.Def_Prove2MeElevenThroughFourteenTightness
-- name    : Prove2MeElevenThroughFourteenTightness
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:26:23.98084+00:00
-- url     : https://prove2.me/theorems/11a89e10-5ef5-5d99-b42b-79f9aaaad63a
-- title:
--   All primitive equality configurations for eleven through fourteen lonely runners — definitions
-- statement:
--   The positive integer speeds are strictly increasing, which labels each set once. The time supremum is over a full closed period. At each time the objective is the least distance to an integer among the moving speeds. Primitive means gcd one. There is one stationary runner, so k moving speeds give k+1 runners.
-- source:
--   Sungkawichai and Trakulthongchai, Eleven, twelve, and thirteen lonely runners, §7.1, and the Goddyn–Wong fourteen-runner example, https://arxiv.org/abs/2604.23906

import Mathlib

namespace Prove2MeElevenThroughFourteenTightness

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

def Listed {k : ℕ} (v : Fin k → ℕ) : Prop :=
  Consecutive v ∨ k=13 ∧ ∀ i, v i=(if i.val<11 then i.val+1 else if i.val=11 then 13 else 24)

end Prove2MeElevenThroughFourteenTightness


