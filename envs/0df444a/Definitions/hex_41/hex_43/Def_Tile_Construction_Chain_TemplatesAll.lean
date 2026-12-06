-- Prove2me | Definitions.hex_41.hex_43.Def_Tile_Construction_Chain_TemplatesAll
-- name    : Tile_Construction_Chain_TemplatesAll
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:08:09.404855+00:00
-- url     : https://prove2.me/theorems/4143bfcc-783d-54c0-ad13-1d29d103b050
-- title:
--   Tile.Construction.Chain.TemplatesAll
-- statement:
--   The own-chain templates of an R5 block, every kind from its generator table.
--
--   Definition layer of module `Tile.Construction.Chain.TemplatesAll` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TemplatesAll.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_97.hex_83.Def_Tile_Construction_Chain_LiftOutBox
import Definitions.hex_00.hex_81.Def_Tile_Construction_Chain_TrvRouteBox
import Definitions.hex_0c.hex_ed.Def_Tile_Construction_Travel_Cells
import Definitions.hex_f4.hex_61.Def_Tile_Construction_Chain_TdmBox

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplatesAll

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Lz)

open Tile.Construction.Model.Scale (Pt)

/-- OUT cells: every cell of an OUT pass (any certified BF OUT table, parity, word of
`Lz n` symbols). -/
def outCells (n : ℕ) : Set Pt :=
  {c | ∃ (T : Tile.Construction.Select.Select.BFOutTable)
          (_ : T ∈ Tile.Construction.Chain.LiftOutBox.outTables) (odd : Bool)
    (w : List (Bool × Bool)), (w.length : ℤ) = Lz n ∧
      c ∈ Tile.Construction.Chain.LiftOutBox.outPassCells T.base.data odd T.outS w}

/-- LIFT cells: every cell of a LIFT pass over `Lz n` stations. -/
def liftCells (n : ℕ) : Set Pt :=
  {c | ∃ (odd : Bool) (sh : List (Bool × Bool)), (sh.length : ℤ) = Lz n ∧
    c ∈ Tile.Construction.Chain.LiftOutBox.liftPass odd sh}

/-- TDM cells: every cell of a TDM pass over `b :: w`, `|b :: w| = Lz n`. -/
def tdmCells (n : ℕ) : Set Pt :=
  {c | ∃ (p b : Bool) (w : List Bool) (u : Position 3), (w.length : ℤ) + 1 = Lz n ∧
    ∃ q ∈ Tile.Construction.Chain.TdmBox.tdmSched p b w u, c =
        Tile.Construction.Chain.TdmBox.tdmLocal w u q}

/-- TRAVEL keyed-route cells: every cell of a `TRVtdn{k}` route over `Lz n` stations. -/
def trvRouteCells (n : ℕ) : Set Pt :=
  {c | ∃ (k : Tile.Construction.Chain.TrvRouteBox.Key) (p : Tile.Construction.Travel.Travel.Parity)
          (w : List Bool),
    (w.length : ℤ) = Lz n ∧ c ∈ Tile.Construction.Chain.TrvRouteBox.routeCells w.length}

theorem liftCells_box (n : ℕ) : ∀ u ∈ liftCells n, stdBox n u := by
  rintro u ⟨odd, sh, hL, hu⟩
  exact Tile.Construction.Chain.LiftOutBox.lift_pass_stdBox n odd sh hL u hu

theorem tdmCells_box (n : ℕ) : ∀ u ∈ tdmCells n, stdBox n u := by
  rintro u ⟨p, b, w, v, hL, q, hq, rfl⟩
  exact Tile.Construction.Chain.TdmBox.tdm_pass_stdBox n p b w v hL q hq

theorem trvRouteCells_box (n : ℕ) : ∀ u ∈ trvRouteCells n, stdBox n u := by
  rintro u ⟨_, _, w, hL, hu⟩
  exact Tile.Construction.Chain.TrvRouteBox.routeCells_stdBox n w hL u hu

end Tile.Construction.Chain.TemplatesAll


