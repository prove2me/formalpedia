-- Prove2me | Definitions.hex_b2.hex_fd.Def_Tile_Construction_Passes_Lift_ProbeNumericGeometry
-- name    : Tile_Construction_Passes_Lift_ProbeNumericGeometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:03:24.158744+00:00
-- url     : https://prove2.me/theorems/b2fd508c-9b90-43f9-af77-9d3cf4fe4f75
-- title:
--   Tile.Construction.Passes.Lift.ProbeNumericGeometry
-- statement:
--   Definitions of `Tile.Construction.Passes.Lift.ProbeNumericGeometry`.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.ProbeNumericGeometry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ProbeNumericGeometry.lean

import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
import Definitions.hex_45.hex_8d.Def_Tile_Construction_Probe_Probe

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeNumericGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Probe.Lu (sourceParity)

open Tile.Construction.Passes.Lift.ProbeGeometry (shape)

/-- The original template selector records only parity/read/emitted flags.
This checks the defining constructor clauses, not tiles or inventory rows. -/
theorem pgeoOf_flags (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    Tile.Construction.Prefix.Q6serGen.pgeoOf p s b = shape (sourceParity p) b
        (Tile.Construction.Prefix.Q6serGen.pdelta s b).1 := by
  cases p <;> cases s <;> cases b <;> rfl

/-- The unchanged numeric localMoves has the entire selected coordinate list.
The ordinal constructor clauses supply the zip-length equality. -/
theorem numeric_positions (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    (Tile.Construction.Probe.Probe.localMoves p s b).map Prod.fst =
      Tile.Construction.Prefix.Q6serGen.pgeom (shape (sourceParity p) b
          (Tile.Construction.Prefix.Q6serGen.pdelta s b).1) := by
  rw [Tile.Construction.Probe.Probe.localMoves_fst, Tile.Construction.Prefix.Q6serGen.ptemplate,
    List.map_fst_zip (le_of_eq (Tile.Construction.Prefix.Q6serGen.plen_ok p s b)),
    pgeoOf_flags]

end Tile.Construction.Passes.Lift.ProbeNumericGeometry


