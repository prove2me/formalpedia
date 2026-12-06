-- Prove2me | Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
-- name    : Tile_Model_Dynamics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:08:52.182309+00:00
-- url     : https://prove2.me/theorems/febbd6eb-bd81-4a11-babd-1da6c796c79c
-- title:
--   Tile.Model.Dynamics
-- statement:
--   Model-neutral transition systems.
--
--   Definition layer of module `Tile.Model.Dynamics` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Model/Dynamics.lean

import Mathlib.Logic.Relation

namespace Tile

namespace Model

/-- A state space equipped with one model-specific transition relation. -/
structure Dynamics (State : Type*) where
  step : State → State → Prop

namespace Dynamics

/-- Zero or more model-specific transitions, necessarily a finite history. -/
def FiniteProduces {State : Type*} (M : Dynamics State) : State → State → Prop :=
  Relation.ReflTransGen M.step

/-- A `Nat`-indexed infinite trajectory beginning at `initial`.  This generic
record deliberately has no limit field: irreversible configurations have a
pointwise-union result, while models with detachment or signal updates need a
different convergence notion. -/
structure OmegaRun {State : Type*} (M : Dynamics State) (initial : State) where
  state : Nat → State
  start : state 0 = initial
  step : ∀ n, M.step (state n) (state (n + 1))

namespace OmegaRun

end OmegaRun

end Dynamics

end Model

end Tile


