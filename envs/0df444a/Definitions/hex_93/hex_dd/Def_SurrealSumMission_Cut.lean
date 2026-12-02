-- Prove2me | Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
-- name    : SurrealSumMission_Cut
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:05:49.548624+00:00
-- url     : https://prove2.me/theorems/93dd1568-27c5-5542-bdf8-e866651b0c57
-- title:
--   The first infinite number from a cut
-- statement:
--   Definition of the first infinite number as the simplest number above all naturals.
-- source:
--   Conway, On Numbers and Games, ch. 2; Gonshor, An Introduction to the Theory of Surreal Numbers, Thm 2.1.

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

/-- The first infinite number, as the simplest number above all naturals. -/
noncomputable def SurrealSumMission_omega : F :=
  SurrealSumMission_SurrealLike.cut (F := F) (Set.range fun n : ℕ => (n : F)) ∅


