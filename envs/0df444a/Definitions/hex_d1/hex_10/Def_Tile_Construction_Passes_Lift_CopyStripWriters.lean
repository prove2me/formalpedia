-- Prove2me | Definitions.hex_d1.hex_10.Def_Tile_Construction_Passes_Lift_CopyStripWriters
-- name    : Tile_Construction_Passes_Lift_CopyStripWriters
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:19:33.486828+00:00
-- url     : https://prove2.me/theorems/d110d611-c8f2-5197-b1ee-1c33b594a999
-- title:
--   Tile.Construction.Passes.Lift.CopyStripWriters
-- statement:
--   LIFT₁ → COPY₀, COPY₀ → COPY₁ and COPY₁ → TRAVEL: the next strip is written by the gate's pass.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.CopyStripWriters` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/CopyStripWriters.lean

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal LIFT₁ transition and its control after a retained prefix. -/
def liftDelta (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool) : Bool ×
    Tile.Construction.Passes.Lift.Lft1Control.State :=
  (Tile.Construction.Passes.Lift.Lft1Control.written s b,
      Tile.Construction.Passes.Lift.Lft1Control.step s b)

def liftAt (s : Tile.Construction.Passes.Lift.Lft1Control.State) (bits : List Bool) (c : Nat) :
    Tile.Construction.Passes.Lift.Lft1Control.State :=
  (bitRun liftDelta s (bits.take c)).2

end Tile.Construction.Passes.Lift.CopyStripWriters


