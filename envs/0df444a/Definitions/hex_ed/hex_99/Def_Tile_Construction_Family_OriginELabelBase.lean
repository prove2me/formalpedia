-- Prove2me | Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase
-- name    : Tile_Construction_Family_OriginELabelBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:28:47.183031+00:00
-- url     : https://prove2.me/theorems/ed99df3e-6607-4a1a-a1e8-c8c13ea71962
-- title:
--   Tile.Construction.Family.OriginELabelBase
-- statement:
--   The pinned origin-e codebook, read through a balanced index tree. -/.
--
--   Definition layer of module `Tile.Construction.Family.OriginELabelBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginELabelBase.lean

import Definitions.hex_ed.hex_37.Def_Tile_Construction_Family_OriginEProbeData_part12_cmd0260_0986

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelBase

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginEProbeData

/-- The string spelled by a native label code. -/
def labelAt (i : Nat) : String := (nativeLabelsTree.get? i).getD ""

end Tile.Construction.Family.OriginELabelBase


