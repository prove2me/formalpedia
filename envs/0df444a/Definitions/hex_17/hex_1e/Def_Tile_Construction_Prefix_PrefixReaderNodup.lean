-- Prove2me | Definitions.hex_17.hex_1e.Def_Tile_Construction_Prefix_PrefixReaderNodup
-- name    : Tile_Construction_Prefix_PrefixReaderNodup
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:18:39.57286+00:00
-- url     : https://prove2.me/theorems/171e30e6-6490-48bc-abcc-6eb0a3c60153
-- title:
--   Tile.Construction.Prefix.PrefixReader late part
-- statement:
--   The Q6SER restoration pass as a pass driver.
--
--   Definition layer of module `Tile.Construction.Prefix.PrefixReader` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that use its theorem nodes (`cell_of_mem`, `q6serNodupObligations`), copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixReader.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
import Theorems.hex_02.hex_73.Thm_Tile_Construction_Prefix_PrefixReader_stationSides_parts

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixReader

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (qrun)

theorem cell_of_mem (s : QState) (b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ localMoves s b) : qcellOK (qcls s b) q.1 = true := by
  have hall := (stationSides_parts s b).2.2.1
  have hmem : q.1 ∈ (qtemplate s b).map Prod.fst := by
    rw [← localMoves_fst]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact List.all_eq_true.mp hall q.1 hmem

set_option backward.isDefEq.respectTransparency false in
/-- The Q6SER distinctness obligations use only station geometry and order. -/
def q6serNodupObligations : q6serDriver.NodupObligations where
  follows := q6serFollows
  follows_step := by
    intro s b h; exact h
  follows_closed := by
    intro s b t b' h hpost
    exact (order_parts t b').1 (h hpost)
  nodup := by
    intro s b final hlive
    change ((localMoves s b ++ [q6serDriver.exit s b final]).map Prod.fst).Nodup
    rw [List.map_append, localMoves_fst]
    cases final with
    | false => exact (stationSides_parts s b).2.2.2.1
    | true => exact (stationSides_parts s b).2.2.2.2.1 (hlive rfl)
  separated := by
    intro j hj s b s' b' hfol q hq q' hq'
    apply cells_apart j hj (qcls s b) (qcls s' b') q.1 q'.1
      (cell_of_mem s b q hq) (cell_of_mem s' b' q' hq')
    intro hc h2
    have hpost := hfol ((order_parts s b).2.1 hc)
    rw [(order_parts s' b').2.2 h2] at hpost
    exact absurd hpost (by decide)

end

end Tile.Construction.Prefix.PrefixReader


