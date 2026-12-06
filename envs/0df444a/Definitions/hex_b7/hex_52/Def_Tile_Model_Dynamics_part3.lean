-- Prove2me | Definitions.hex_b7.hex_52.Def_Tile_Model_Dynamics_part3
-- name    : Tile_Model_Dynamics_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:13:03.49881+00:00
-- url     : https://prove2.me/theorems/b752fa27-fd5d-4ce3-899f-f3bf182d6219
-- title:
--   Tile.Model.Dynamics (part 3)
-- statement:
--   Model-neutral transition systems.
--
--   Part 3 of the definition layer of module `Tile.Model.Dynamics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Model/Dynamics.lean

import Definitions.hex_79.hex_07.Def_Tile_Model_Dynamics_part2
import Mathlib.Logic.Relation

namespace Tile

namespace Model

namespace Dynamics

/-- Backwards-compatible generic name for finite reflexive-transitive closure.
Concrete models that support infinite results add a separate result operation;
an arbitrary state space has no canonical limit. -/
abbrev Produces {State : Type*} (M : Dynamics State) : State → State → Prop :=
  M.FiniteProduces

theorem produces_refl {State : Type*} (M : Dynamics State) (s : State) :
    M.Produces s s := Relation.ReflTransGen.refl

namespace OmegaRun

/-- Every finite stage of an omega run is reached by a finite prefix. -/
theorem finiteProduces_state {State : Type*} {M : Dynamics State}
    {initial : State} (run : M.OmegaRun initial) (n : Nat) :
    M.FiniteProduces initial (run.state n) := by
  induction n with
  | zero =>
      change Relation.ReflTransGen M.step initial (run.state 0)
      rw [run.start]
  | succ n ih =>
      exact ih.tail (by simpa [Nat.add_comm] using run.step n)

end OmegaRun

end Dynamics

end Model

end Tile


