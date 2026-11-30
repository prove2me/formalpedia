-- Prove2me | Definitions.hex_14.hex_ac.Def_MarkovScatteringPlanar_FirstReturn
-- name    : MarkovScatteringPlanar_FirstReturn
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:13:09.976892+00:00
-- url     : https://prove2.me/theorems/14ac4dc6-b4db-407c-852e-ca0609e68ff6
-- title:
--   Planar scattering definitions and support in FirstReturn
-- statement:
--   Defines the mass function and expectation of the first positive return time.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/FirstReturn.lean

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_c3.hex_02.Def_MarkovScatteringPlanar_FiniteReturn
import Definitions.hex_eb.hex_08.Def_MarkovScatteringPlanar_TraceKernel

/-! The positive-time first-return distribution and its first moment, on a chain
and on its true first-hit trace. -/

namespace MarkovScattering.FiniteReturn

open Filter Topology

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Probability that the first return occurs on step `n+1`: survive `n` steps,
then take one transition to the root. -/
def firstReturnMass (P : Ω → Ω → ℝ) (r : Ω) (n : ℕ) : ℝ :=
  ∑ x, beforeReturn P r n x * P x r

def survival (P : Ω → Ω → ℝ) (r : Ω) (n : ℕ) : ℝ :=
  ∑ x, beforeReturn P r n x

/-- Return time in ordinary step units of the supplied transition matrix. -/
def expectedFirstReturn (P : Ω → Ω → ℝ) (r : Ω) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * firstReturnMass P r n

namespace RootedChain

variable (M : RootedChain Ω)

end RootedChain
end
end MarkovScattering.FiniteReturn


