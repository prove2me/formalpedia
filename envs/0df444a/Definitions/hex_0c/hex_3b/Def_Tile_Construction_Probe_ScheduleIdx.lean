-- Prove2me | Definitions.hex_0c.hex_3b.Def_Tile_Construction_Probe_ScheduleIdx
-- name    : Tile_Construction_Probe_ScheduleIdx
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:04:55.599108+00:00
-- url     : https://prove2.me/theorems/0c3bd31b-f926-55a7-81e8-f050e308c3f6
-- title:
--   Tile.Construction.Probe.ScheduleIdx
-- statement:
--   Index-level schedule of the diagnostic PROBE chronology.
--
--   Definition layer of module `Tile.Construction.Probe.ScheduleIdx` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ScheduleIdx.lean

import Definitions.hex_79.hex_f7.Def_Tile_Construction_Probe_RowFrame
import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
import Definitions.hex_0a.hex_1c.Def_Tile_Construction_Probe_ResetData

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

abbrev IdxEntry := Key × ℕ

def addKey (u v : Key) : Key :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def shiftEntries (v : Key) (es : List IdxEntry) : List IdxEntry :=
  es.map fun e => (addKey v e.1, e.2)

/-- The same right-anchored station recursion as `Driver.passSchedule`, on
numeric template entries. -/
def passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    State → List Bool → List IdxEntry
  | _, [] => []
  | s, b :: rest => shiftEntries (origin rest.length) (template s b) ++
      passKeys step template origin (step s b) rest

def entryIdx (e : Entry) : IdxEntry := (e.cell, e.2.2.2)

def chainPieceIdx (part : CKind × ℤ) : List IdxEntry :=
  (chainTmpl part.1).map fun e =>
    (addKey (col part.2) (Entry.cell e), e.2.2.2)

def chainRouteIdx : List (CKind × ℤ) → List IdxEntry
  | [] => []
  | part :: rest => chainPieceIdx part ++ chainRouteIdx rest

def chainIdx (C M : ℕ) : List IdxEntry :=
  chainRouteIdx ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))

def rowOffsetKey (C M : ℕ) (ds : List Bool) (k : ℕ) : Key :=
  (32 * ((C : ℤ) - M + (probeTail ds k).length),
   17 * ((k : ℤ) + 1), -14)

def probePassIdx (p : Parity) (v : Key) : PState → List Bool → List IdxEntry
  := passKeys (fun s b => (pdelta s b).2)
       (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
       (fun k => (-32 * (k : ℤ), 0, 0))

def resetColumnsIdx (p : Parity) (n : ℕ) : Bool → List Bool → List IdxEntry
  := passKeys (fun _ _ => false)
       (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
       (fun k => col k)

def resetIdx (p : Parity) (n : ℕ) : List IdxEntry :=
  (resetTail p).map entryIdx ++
    resetColumnsIdx p n true (List.replicate (n + 1) false) ++
    shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)

def roundIdx (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k)) ++
    shiftEntries (rowOffsetKey C M ds k)
      (resetIdx (rowParity k) (probeTail ds k).length)

def entryScheduleIdx (C M : ℕ) (ds : List Bool) : ℕ → List IdxEntry
  | 0 => chainIdx C M
  | k + 1 => entryScheduleIdx C M ds k ++ roundIdx C M ds k

/-- The same chain, continuing rounds, and terminal probe pass as the
canonical schedule, computed entirely on coordinate keys and template rows. -/
def completeScheduleIdx (C M : ℕ) (ds : List Bool) : List IdxEntry :=
  entryScheduleIdx C M ds (val ds) ++
    probePassIdx (rowParity (val ds)) (rowOffsetKey C M ds (val ds))
      pInitial (probeWord (rowWord ds (val ds)))

/-- Decode an index-level entry only at the bridge boundary. -/
def decodeIdx (e : IdxEntry) : Key × PhysicalTile 3 Label :=
  (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)

/-- The coordinate representation of a physical placement. -/
def placementKey (S : System 3 Label) (pl : S.Placement) :
    Key × PhysicalTile 3 Label := (keyPos pl.position, pl.tile)

def moveKey (m : PhysicalMove 3 Label) : Key × PhysicalTile 3 Label :=
  (keyPos m.1, m.2)

end Tile.Construction.Probe.ScheduleIdx


