-- Prove2me | Definitions.hex_f1.hex_a5.Def_WF_Centralization
-- name    : WF_Centralization
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:06:48.822343+00:00
-- url     : https://prove2.me/theorems/f1a5ef01-0f5c-5844-867b-4d1bcf9a0d2d
-- title:
--   Definitions from Centralization: degreeCentralization, degreeSpread
-- statement:
--   Definitions used in the formal proof of Theorems from Wasserman and Faust, Social Network Analysis: `degreeCentralization`, `degreeSpread`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Centralization.lean

import Mathlib

open Finset SimpleGraph

namespace WassermanFaust

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The numerator of Freeman's index: `∑ᵢ [d(n*) - d(nᵢ)]`. -/
def degreeSpread (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, (G.maxDegree - G.degree v)

/-- Freeman's group degree centralization index `C_D`. -/
noncomputable def degreeCentralization (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  degreeSpread G / ((Fintype.card V - 1 : ℕ) * (Fintype.card V - 2 : ℕ) : ℝ)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

end WassermanFaust


