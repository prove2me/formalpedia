-- Prove2me | Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
-- name    : Tile_Construction_Prefix_EvenStationHeads
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:56:41.460316+00:00
-- url     : https://prove2.me/theorems/849eb8f2-0016-50ab-a031-1da01e07aa72
-- title:
--   Tile.Construction.Prefix.EvenStationHeads
-- statement:
--   The fine head namespace of the even Q6SER station.
--
--   Definition layer of module `Tile.Construction.Prefix.EvenStationHeads` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStationHeads.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- The head of the even launch port `lo e head n` (outside the namespace). -/
def loE : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,"

/-- The head of the even reader port `ln e head 0`. -/
def ln0E : String := "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0"

/-- The final fork's reset-start port. -/
def doneE : String := "c43-r1-reset-start[e,Q6SER-complete]"

/-- The heads of every other even station label. -/
def restE : List String :=
  ["c43-r1-north[north17[base,bi[e,e:kQ6SER.",
   "c43-r1-north[north17[base,cp[e,e:kQ6SER.",
   "c43-r1-north[north17[base,branch[e,e:kQ6SER.",
   "c43-r1-north[north17[base,q[e,e:kQ6SER.",
   "c43-r1-north[north17[base,d[e,e:kQ6SER.",
   "c43-r1-north[north17[base,sa[e,e:kQ6SER.",
   "c43-r1-north[north17[base,store[e,e:kQ6SER.",
   "c43-r1-north[north17[base,np[e,e:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[e,e:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[e,e:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[e,e:kQ6SER.",
   "c43-r1-north[north17[base,return[e,e:kQ6SER.",
   "c43-r1-north[north17[bridge,e,e:kQ6SER.",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.B",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.D",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.M",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.A",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.P",
   "c43-r1-north[north17[base,lo[e,e:kQ6SER.E",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.B",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.D",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.M",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.A",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.P",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.E",
   "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,1",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[e,e:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,e,e:kQ6SER.",
   "c43-r1-guide-in[e,Q6SER.",
   "c43-r1-edge[guide,e,Q6SER.",
   "c43-r1-guide-fork[e,Q6SER.",
   "c43-r1-reset-start[e,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[e,Q6SER.",
   "c43-r1-Q6SER-double-out[e,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,e,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[e,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[e,Q6SER.",
   "c43-r1-Q6SER[backwrite,e,",
   "c43-r1-edge[Q6SER,backwrite,e,"]

/-- **The namespace of the even station labels** (all but the launch port). -/
def heads : List String := ln0E :: doneE :: restE

/-- A label under one of the even station heads. -/
abbrev EvenNs (ℓ : String) : Prop := HeadIn heads ℓ

/-- The head of an even north port with role `r`: `northBase` opened, the role, the parity
`e`, the even state prefix `e:k` and the state-name root `Q6SER.`. -/
def northC (r : List Char) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e', ','] ++ r ++ ['[', 'e', ',', 'e', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.']

/-- The head of the even bridge port (`northBase` with the bridge role, parity `e`). -/
def bridgeC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k', 'Q', '6', 'S', 'E', 'R', '.']

/-- The north roles whose even spelling lies under one head each (`northPortSpell`, all
constructors but `lo`, `ln` and `bridge`). -/
def rolesC : List (List Char) :=
  [['b', 'i'], ['c', 'p'], ['b', 'r', 'a', 'n', 'c', 'h'], ['q'], ['d'], ['s', 'a'],
   ['s', 't', 'o', 'r', 'e'], ['n', 'p'], ['e', 'v', 'e', 'n', '-', 'j', 'o', 'g'], ['e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p'], ['o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r'],
   ['r', 'e', 't', 'u', 'r', 'n']]

/-- The heads of the even north ports with one head per role, and the bridge. -/
def portsC : List (List Char) := rolesC.map northC ++ [bridgeC]

/-- The initials of the non-HEAD state names after `Q6SER.`. -/
def initialsC : List Char := ['B', 'D', 'M', 'A', 'P', 'E']

/-- The heads of the role `r` refined by the state initial (the HEAD state excluded). -/
def stateHeadsC (r : List Char) : List (List Char) :=
  initialsC.map fun c => northC r ++ [c]

/-- The `z9-down[z9-down[` wrapper of `labelSpell (.downDown _)`. -/
def wrapC (c : List Char) : List Char := ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ c

/-- The heads of the even guide, dormant reset, double store, seal mark and BACKWRITE labels. -/
def auxC : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ',', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '[', 'c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ',', 'c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ',']]

/-- `restE` generated: the one-head ports, the `lo` and `ln` ports refined by state initial, the
`ln` HEAD port at index 1, the wrapped north ports, and the auxiliary heads. -/
def restC : List (List Char) :=
  portsC ++ stateHeadsC (['l', 'o']) ++ stateHeadsC (['l', 'n']) ++
    [northC (['l', 'n']) ++ ['H', 'E', 'A', 'D', ',', '1']] ++
    (northC (['l', 'o']) :: northC (['l', 'n']) :: portsC).map wrapC ++ auxC

/-- The reader port head `ln0E` as characters: `northC "ln"` at the HEAD state, index 0. -/
def ln0C : List Char := northC (['l', 'n']) ++ ['H', 'E', 'A', 'D', ',', '0']

/-- The final reset port `doneE` as characters. -/
def doneC : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'Q', '6', 'S', 'E', 'R', '-', 'c', 'o', 'm', 'p', 'l', 'e', 't', 'e', ']']

/-- `heads` generated. -/
def headsChars : List (List Char) := ln0C :: doneC :: restC

/-- A character prefix incomparable with every member of `H`.  Reducible, so `decide` finds the
list instances through it without a new global instance in this widely imported module. -/
abbrev CharSepIn (H : List (List Char)) (pc : List Char) : Prop := ∀ c ∈ H, ¬ pc <+: c ∧ ¬ c <+: pc

end Tile.Construction.Prefix.EvenStationHeads


