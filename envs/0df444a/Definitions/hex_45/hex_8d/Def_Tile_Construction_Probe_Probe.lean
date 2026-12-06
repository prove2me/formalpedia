-- Prove2me | Definitions.hex_45.hex_8d.Def_Tile_Construction_Probe_Probe
-- name    : Tile_Construction_Probe_Probe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T02:27:26.946817+00:00
-- url     : https://prove2.me/theorems/458db27a-0421-5574-a56f-877760d63ddd
-- title:
--   Tile.Construction.Probe.Probe
-- statement:
--   The PROBE6 pass as a pass driver.
--
--   Definition layer of module `Tile.Construction.Probe.Probe` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Probe.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_29.hex_2b.Def_Tile_Construction_Prefix_PrefixReader
import Definitions.hex_ae.hex_35.Def_Tile_Construction_Prefix_ReaderProbeStationSides

set_option autoImplicit false

namespace Tile.Construction.Probe.Probe

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

/-- The physical station route read in state `s` with bit `b` at parity `p`. -/
def localMoves (p : Parity) (s : PState) (b : Bool) : List (PhysicalMove 3 Label) :=
  (ptemplate p s b).map (stock.decode (N := labelCount))

/-- The LU tile entered in state `s`. -/
def luTile (p : Parity) (s : PState) : PhysicalTile 3 Label := tileOf (pLu p s)

/-- The handoff tile after a pass ending in `t` (row `0` when there is none;
never used there). -/
def headTile (p : Parity) (t : PState) : PhysicalTile 3 Label := tileOf ((pHead p t).getD 0)

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **One PROBE6 pass** at parity `p`, as a pass driver. -/
def probeDriver (p : Parity) : Driver 3 Label where
  State := PState
  step := fun s b => (pdelta s b).2
  shift := pos (-32) 0 0
  template := localMoves p
  first := fun s _ => (pos (-1) 1 1, luTile p s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile p (pdelta s b).2)
    else (pos 31 1 1, luTile p (pdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => (pHead p (pdelta s b).2).isSome

theorem localMoves_fst (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = (ptemplate p s b).map Prod.fst := by
  simp [localMoves, Tile.Checker.TreeStock.Stock.decode, Function.comp_def]

theorem localMoves_geometry (p : Parity) (s : PState) (b : Bool) :
    ∀ q ∈ localMoves p s b,
      -1 ≤ q.1 0 ∧ q.1 0 ≤ 31 ∧
      (q.1 0 = -1 → q.1 2 ≤ 2 ∧ q.1 ≠ pos (-1) 1 0) ∧
      (q.1 0 = 31 → q.1 = pos 31 1 0 ∨ 6 ≤ q.1 2) := by
  intro q hq
  have hmem : q.1 ∈ pgeom (pgeoOf p s b) := by
    rw [← ptemplate_fst, ← localMoves_fst]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  have h := pcell_ok p s b q.1 hmem
  simpa [pcellOK, imp_iff_not_or] using h

/-- The extent of the PROBE6 templates: the slab `-1 ≤ x ≤ 31`, shift `-32`. -/
def probeExtent (p : Parity) : (probeDriver p).Extent where
  axis := 0
  lo := -1
  hi := 31
  Lo := fun q => q 2 ≤ 2 ∧ q ≠ pos (-1) 1 0
  Hi := fun q => q = pos 31 1 0 ∨ 6 ≤ q 2
  lo_lt_hi := by norm_num
  shift_axis := by simp [probeDriver, pos]
  extent := fun s b q hq =>
    ⟨(localMoves_geometry p s b q hq).1, (localMoves_geometry p s b q hq).2.1⟩
  lo_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.1 h
  hi_face := fun s b q hq h => (localMoves_geometry p s b q hq).2.2.2 h
  faces_apart := by
    rintro q (rfl | h6) ⟨h1, h2⟩
    · apply h2
      funext axis
      fin_cases axis <;> simp [probeDriver, pos, Position.translate_apply]
    · simp [probeDriver, pos, Position.translate_apply] at h1
      omega
  exit_extent := by
    intro s b _
    simp [probeDriver, pos]
  exit_lo := by
    intro s b _ h
    exfalso
    simp [probeDriver, pos] at h

end Tile.Construction.Probe.Probe


