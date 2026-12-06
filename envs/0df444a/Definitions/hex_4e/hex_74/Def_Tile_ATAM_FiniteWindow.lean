-- Prove2me | Definitions.hex_4e.hex_74.Def_Tile_ATAM_FiniteWindow
-- name    : Tile_ATAM_FiniteWindow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:02.839643+00:00
-- url     : https://prove2.me/theorems/4e7451e2-4c58-4fb5-a2af-f6dc39e8a9df
-- title:
--   Tile.ATAM.FiniteWindow
-- statement:
--   Finite window lemma.
--
--   Definition layer of module `Tile.ATAM.FiniteWindow` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/FiniteWindow.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal
import Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
import Definitions.hex_e7.hex_34.Def_Tile_ATAM_PointwiseInvariant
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

set_option autoImplicit false

namespace Tile

namespace ATAM

open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem System.finite_window (S : System d Label)
    (F : Finset (Position d))
    {st : S.State} (hst : S.Producible st) :
    ∃ fin : S.State, S.FiniteProduces S.seedState fin ∧
      Configuration.IsSubconfiguration fin.1 st.1 ∧
      ∀ p ∈ F, fin.1 p = st.1 p := by
  rcases hst with hfin | ⟨run, rfl⟩
  · exact ⟨st, hfin, Configuration.isSubconfiguration_refl _, fun _ _ => rfl⟩
  · obtain ⟨N, hN⟩ := run.finite_eventually_eq_limitRaw S F
    exact ⟨run.state N,
      S.omega_stage_finiteProduces run N,
      run.stage_le_limitRaw S N,
      fun p hp => hN N (le_refl N) p hp⟩

end ATAM

end Tile


