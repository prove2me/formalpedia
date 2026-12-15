-- Prove2me | Definitions.hex_4e.hex_dc.Def_WF_Census
-- name    : WF_Census
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:06:49.167239+00:00
-- url     : https://prove2.me/theorems/4edc73f6-10b9-5c24-bfbc-721b1130e8a2
-- title:
--   Definitions from Census: dyadAsym, dyadMutual, dyadNull
-- statement:
--   Definitions used in the formal proof of Theorems from Wasserman and Faust, Social Network Analysis: `dyadAsym`, `dyadMutual`, `dyadNull`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/HollandLeinhardt/Census.lean

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The mutual dyad `i ⇄ j`. -/
def dyadMutual : IsoClass 2 := ⟦fun _ _ => true⟧
/-- The asymmetric dyad `i → j`. -/
def dyadAsym : IsoClass 2 := ⟦fun a b => decide (a < b)⟧
/-- The null dyad. -/
def dyadNull : IsoClass 2 := ⟦fun _ _ => false⟧

variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

end HollandLeinhardt


