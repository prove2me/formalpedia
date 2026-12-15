-- Prove2me | Definitions.hex_94.hex_15.Def_E128_Grotzsch
-- name    : E128_Grotzsch
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:05.298186+00:00
-- url     : https://prove2.me/theorems/94152c9c-675d-5c58-b67e-30ee3751e3c8
-- title:
--   Definitions from Grotzsch: apexFold, grotzsch, grotzschEdges, instDecidableRelFinOfNatNatAdjGrotzsch, outer
-- statement:
--   Definitions used in the formal proof of Erdos Problem 128: `apexFold`, `grotzsch`, `grotzschEdges`, `instDecidableRelFinOfNatNatAdjGrotzsch`, `outer`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Grotzsch.lean

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

namespace Erdos128.Slab

open Finset

/-- The 20 edges of the Grötzsch graph. -/
def grotzschEdges : List (Fin 11 × Fin 11) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 4), (5, 1), (6, 0), (6, 2), (7, 1), (7, 3), (8, 2), (8, 4), (9, 3), (9, 0),
   (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

/-- The Grötzsch graph. -/
def grotzsch : SimpleGraph (Fin 11) where
  Adj a b := (a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel grotzsch.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ grotzschEdges ∨ (b, a) ∈ grotzschEdges))

/-- The outer cycle `u₀ … u₄`. -/
def outer (i : Fin 5) : Fin 11 := Fin.castLE (by norm_num : 5 ≤ 11) i

/-- The fold `u_i ↦ i`, `w_i ↦ i`, `z ↦ 0`. -/
def apexFold : Fin 11 → Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0]

end Erdos128.Slab


