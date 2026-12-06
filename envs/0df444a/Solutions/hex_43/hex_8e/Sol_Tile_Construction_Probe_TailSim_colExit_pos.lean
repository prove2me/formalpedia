-- Prove2me | solution 1 for Tile.Construction.Probe.TailSim.colExit_pos
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:05:12.374806+00:00
-- url     : https://prove2.me/submissions/ea73210a-9275-4c49-ad9f-facf016ab3dd

import Theorems.hex_72.hex_97.Thm_Tile_Construction_Probe_TailSim_colHead_pos

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem colExit_pos_proof (s : Fin 4) (p : Parity) (final : Bool) :
    (colExitS s p final).1 = (dec (Tile.Construction.Probe.Reset.colExit p final)).1 := by
  cases final
  · change Position.translate (cellPos (col (-1))) (colFirstS s p false).1 =
      (dec (atE (col (-1)) (Tile.Construction.Probe.Reset.colHead p false))).1
    rw [Tile.Construction.Chain.Chain.dec_atE, colHead_pos]
    rfl
  · have h := Tile.Construction.Reset.TailHead.head_position p 0
    have he : Tile.Construction.Probe.Reset.colExit p true =
        Tile.Construction.Reset.TailHead.headEntry p 0 := by
      cases p <;> rfl
    change (Tile.Construction.Reset.TailHead.headSourceMove p 0).1 = _
    rw [he]
    exact h.symm

end Tile.Construction.Probe.TailSim



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.TailSim in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Prefix.ProbeTailDrivers in
open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL) in
open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead) in
theorem solution :
    ∀ (s : Fin 4) (p : Parity) (final : Bool),
    (colExitS s p final).1 = (dec (Tile.Construction.Probe.Reset.colExit p final)).1 :=
  @Tile.Construction.Probe.TailSim.colExit_pos_proof
end
