-- Prove2me | Definitions.hex_4f.hex_7f.Def_Tile_Construction_Family_ProbeTailFCombinedTransport
-- name    : Tile_Construction_Family_ProbeTailFCombinedTransport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:01:21.246342+00:00
-- url     : https://prove2.me/theorems/4f7f3426-54f8-594a-924b-3379d47a18b8
-- title:
--   Tile.Construction.Family.ProbeTailFCombinedTransport
-- statement:
--   One source grammar serves closed PROBE, reset and private CHAIN queries.
--
--   Definition layer of module `Tile.Construction.Family.ProbeTailFCombinedTransport` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailFCombinedTransport.lean

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailFCombinedTransport

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.FrameZero.ProbeTailOwnClass (HProbe HP5)

open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads ChainCls)

open Tile.Construction.Family.ProbeTailFSourceExclusion (SourceOK)

/-- Query heads served by the common five-component F source proof. -/
def heads : List String := HP5 ++ chainHeads

end Tile.Construction.Family.ProbeTailFCombinedTransport


