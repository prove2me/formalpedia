-- Prove2me | Definitions.hex_6b.hex_96.Def_Tile_ATAM_Terminal_part2
-- name    : Tile_ATAM_Terminal_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:03.457369+00:00
-- url     : https://prove2.me/theorems/6b96c27e-7ac0-4144-a40a-930dd15ef9ee
-- title:
--   Tile.ATAM.Terminal (part 2)
-- statement:
--   Producibility, frontier, and terminality.
--
--   Part 2 of the definition layer of module `Tile.ATAM.Terminal` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Terminal.lean

import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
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

theorem seed_producible (S : System d Label) :
    S.Producible S.seedState :=
  S.seed_produces_self

/-- Source terminality is equivalent to failure of every local attachment
candidate. -/
theorem terminal_iff_no_canAttach (S : System d Label)
    (assembly : S.State) :
    S.Terminal assembly ↔
      ∀ p tile, ¬S.CanAttach assembly p tile := by
  constructor
  · intro hterminal p tile hattach
    exact hterminal (S.attachState assembly p tile hattach)
      (S.canAttach_oneStep assembly p tile hattach)
  · intro hnone after hstep
    rcases hstep.exists_canAttach S with ⟨p, tile, hattach⟩
    exact hnone p tile hattach

/-- A terminal state has no proper finite descendant: any finite production
starting there is the reflexive production. -/
theorem Terminal.eq_of_finiteProduces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.FiniteProduces before after) : after = before := by
  change Relation.ReflTransGen S.OneStep before after at hproduces
  induction hproduces with
  | refl => rfl
  | @tail middle finish hprefix hstep ih =>
      rw [ih] at hstep
      exact (hterminal finish hstep).elim

/-- A terminal state has no proper finite-or-omega descendant.  In the omega
case the very first required transition contradicts terminality. -/
theorem Terminal.eq_of_produces (S : System d Label)
    {before after : S.State} (hterminal : S.Terminal before)
    (hproduces : S.Produces before after) : after = before := by
  rcases hproduces with hfinite | homega
  · exact hterminal.eq_of_finiteProduces S hfinite
  · rcases homega with ⟨run, _hresult⟩
    have hstep := run.step 0
    rw [run.start] at hstep
    exact (hterminal (run.state 1) hstep).elim

end System

end ATAM

end Tile


