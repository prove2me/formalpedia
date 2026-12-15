-- Prove2me | Definitions.hex_b5.hex_5f.Def_E128_Basic
-- name    : E128_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:45:12.919618+00:00
-- url     : https://prove2.me/theorems/b55f2a02-c336-5a7f-85de-c9acd303d9f7
-- title:
--   Definitions from Basic: DenseOnHalves, Statement
-- statement:
--   Definitions used in the formal proof of Erdos Problem 128: `DenseOnHalves`, `Statement`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Basic.lean

import Mathlib

namespace Erdos128

open SimpleGraph

/-- Every vertex set of size at least `⌊n/2⌋` induces more than `n²/50` edges. -/
def DenseOnHalves {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2

/-- Erdős Problem 128, exactly as stated in formal-conjectures. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) → ¬ G.CliqueFree 3

end Erdos128


