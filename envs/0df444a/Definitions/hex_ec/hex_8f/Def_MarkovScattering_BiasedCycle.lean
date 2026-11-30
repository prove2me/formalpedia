-- Prove2me | Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
-- name    : MarkovScattering_BiasedCycle
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:19:05.536563+00:00
-- url     : https://prove2.me/theorems/ec8f2b86-d55a-5d09-8324-adb58448eddb
-- title:
--   Edge weights, displacement and shell for a tilted finite cycle
-- statement:
--   Defines exponential weights for the two directed edges of a cycle, their row normalization, the signed drift, energy–momentum pair and its Minkowski square.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeCycle.lean#L21-L161

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
namespace MarkovScattering.Spacetime

noncomputable section

open scoped BigOperators

def cycleWeight (n : ℕ) (η : ℝ) (x y : ZMod n) : ℝ :=
  (if y = x + 1 then Real.exp η else 0) +
  (if y = x - 1 then Real.exp (-η) else 0)

def cycleEnergy (η : ℝ) : ℝ := Real.exp η + Real.exp (-η)
def cycleKernel (n : ℕ) (η : ℝ) (x y : ZMod n) : ℝ :=
  cycleWeight n η x y / cycleEnergy η
def cycleDrift (n : ℕ) (η : ℝ) (x : ZMod n) : ℝ :=
  cycleKernel n η x (x + 1) - cycleKernel n η x (x - 1)

/-- Energy and the unnormalized first moment of the observer's displacement. -/
def cycleShell (n : ℕ) (η : ℝ) (x : ZMod n) : ℝ × ℝ :=
  (cycleEnergy η, cycleEnergy η * cycleDrift n η x)
def cycleBoost (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cosh s + z.2 * Real.sinh s, z.2 * Real.cosh s + z.1 * Real.sinh s)

def cycleMinkowskiSquare (z : ℝ × ℝ) : ℝ := z.1 ^ 2 - z.2 ^ 2

end
end MarkovScattering.Spacetime


