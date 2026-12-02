-- Prove2me | Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike
-- name    : SurrealSumMission_OrdinalLike
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:14:50.534148+00:00
-- url     : https://prove2.me/theorems/041786a6-65a9-524b-9d04-c35f0decae28
-- title:
--   Ordinals as numbers with empty right options
-- statement:
--   An ordinal is made explicit as a number with no right options which is the simplest number above its left options: x = {xᴸ | }. The powers ωⁿ are the corresponding field powers of the first infinite cut.
-- source:
--   Conway, On Numbers and Games, ch. 2; derived from surreal_ai/Main/GeneticFunction.lean.

import Mathlib
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut

variable (F : Type*) [SurrealSumMission_SurrealLike F]

/-- An ordinal is a surreal number with no right options which is the simplest
number above all its left options: $x = \{x^L \mid\}$. Made explicit from the
Conway cut and option data instead of being an abstract predicate. -/
def SurrealSumMission_IsOrdinal (x : F) : Prop :=
  IsEmpty (SurrealSumMission_SurrealLike.right (F := F) x) ∧
    SurrealSumMission_SurrealLike.cut (F := F)
      (Set.range fun i : SurrealSumMission_SurrealLike.left (F := F) x =>
        SurrealSumMission_SurrealLike.leftm (F := F) x i) ∅ = x

/-- The powers of $\omega$, identified with the corresponding field powers of
the first infinite cut. -/
noncomputable def SurrealSumMission_omegaPow (n : ℕ) : F :=
  SurrealSumMission_omega F ^ n


