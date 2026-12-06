-- Prove2me | Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
-- name    : Tile_ATAM_Sequence_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:34:41.414047+00:00
-- url     : https://prove2.me/theorems/74406277-16e6-43bd-abe9-583e56a594b9
-- title:
--   Tile.ATAM.Sequence (part 3)
-- statement:
--   Finite and omega aTAM assembly sequences.
--
--   Part 3 of the definition layer of module `Tile.ATAM.Sequence` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Sequence.lean

import Definitions.hex_02.hex_ba.Def_Tile_ATAM_Sequence_part2
import Definitions.hex_bb.hex_3d.Def_Tile_ATAM_System_part3
import Definitions.hex_ff.hex_fc.Def_Tile_Assembly_Omega_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace OmegaSequence

/-- Every fixed finite set of cells stabilizes exactly to its limit pattern at
one common finite stage. -/
theorem finite_eventually_eq_limitRaw (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (region : Finset (Geometry.Position d)) :
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      (run.state n).1 p = run.limitRaw S p :=
  (run.toOmegaChain S).finite_eventually_eq_limit region

end OmegaSequence

theorem FiniteProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.FiniteProduces before after) : S.Produces before after :=
  Or.inl h

theorem OmegaProduces.toProduces (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after) : S.Produces before after :=
  Or.inr h

theorem seed_produces_self (S : System d Label) :
    S.Produces S.seedState S.seedState :=
  (S.seed_finitelyProduces_self).toProduces S

end System

end ATAM

end Tile


