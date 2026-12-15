-- Prove2me | Definitions.hex_36.hex_3e.Def_WF_Bernoulli
-- name    : WF_Bernoulli
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:07:11.533224+00:00
-- url     : https://prove2.me/theorems/363e3096-b02e-55b3-a58d-33e928a5b665
-- title:
--   Definitions from Bernoulli: IsBernoulli, arcs, dyadOf, dyadProb
-- statement:
--   Definitions used in the formal proof of Theorems from Wasserman and Faust, Social Network Analysis: `IsBernoulli`, `arcs`, `dyadOf`, `dyadProb`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Bernoulli.lean

import Mathlib
import Definitions.hex_4e.hex_dc.Def_WF_Census

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

end Homogeneous

/-- The type of a dyad from its two arc indicators `i → j` and `j → i`. -/
def dyadOf (x y : Bool) : IsoClass 2 :=
  if x && y then dyadMutual else if x || y then dyadAsym else dyadNull

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The arc indicators, indexed by ordered pairs of distinct nodes. -/
def arcs (X : Ω → Fin g → Fin g → Bool) : {x : Fin g × Fin g // x.1 ≠ x.2} → Ω → Bool :=
  fun x ω => X ω x.1.1 x.1.2

/-- The **Bernoulli random digraph**: the arcs `i → j` (`i ≠ j`) are independent, and each is
present with probability `p`. -/
structure IsBernoulli (μ : Measure Ω) (X : Ω → Fin g → Fin g → Bool) (p : ℝ) : Prop where
  measurable : ∀ i j, Measurable fun ω => X ω i j
  indep : iIndepFun (arcs X) μ
  prob : ∀ i j, i ≠ j → μ.real {ω | X ω i j = true} = p

/-- Probability of a dyad type when each arc is present with probability `p`. -/
noncomputable def dyadProb (p : ℝ) (u : IsoClass 2) : ℝ :=
  ∑ x ∈ ({x | dyadOf x.1 x.2 = u} : Finset (Bool × Bool)),
    (if x.1 then p else 1 - p) * (if x.2 then p else 1 - p)

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

end WassermanFaust


