-- Prove2me | Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass
-- name    : Tile_Construction_Family_ProbeTailChainPrivateClass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:48:52.526941+00:00
-- url     : https://prove2.me/theorems/c901c71f-1f18-4130-a4ff-8393e01d4e25
-- title:
--   Tile.Construction.Family.ProbeTailChainPrivateClass
-- statement:
--   The four private CHAIN namespaces, kept separate from `P5Cls`.
--
--   Definition layer of module `Tile.Construction.Family.ProbeTailChainPrivateClass` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailChainPrivateClass.lean

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailChainPrivateClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

/-- Private internal heads of the actual odd CHAIN, distinct from P5Cls.
The completed-Q6 input and final PROBE launch are deliberately outside it. -/
def chainHeads : List String :=
  ["c43-r1-Q6SER-working-reset[", "c43-r1-Q6SER-periodic-return[",
   "c43-r1-Q6SER-direct-return[", "c43-r1-Q6SEAL-odd["]

abbrev ChainCls (s : String) : Prop := HeadIn chainHeads s

/-- Only these three catalogue schemas remain for the private CHAIN class. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ => True
  | _ => False

end Tile.Construction.Family.ProbeTailChainPrivateClass


