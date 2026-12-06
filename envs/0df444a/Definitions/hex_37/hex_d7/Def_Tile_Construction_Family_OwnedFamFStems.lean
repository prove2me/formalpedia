-- Prove2me | Definitions.hex_37.hex_d7.Def_Tile_Construction_Family_OwnedFamFStems
-- name    : Tile_Construction_Family_OwnedFamFStems
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:48:07.826705+00:00
-- url     : https://prove2.me/theorems/37d7eead-2ecd-4995-bcf5-48854ff34181
-- title:
--   Tile.Construction.Family.OwnedFamFStems
-- statement:
--   Family `f` against the odd Q6SER heads: the stem predicate and its leaf tactic.
--
--   Definition layer of module `Tile.Construction.Family.OwnedFamFStems` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFStems.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamF

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedSplit

/-- The odd Q6SER heads other than the launch port. -/
abbrev H : List String := ln0H :: Hrest

/-- What follows `port[` in every base head: parity `o` and the root letter `Q`. -/
def qL : List Char := ['o', ',', 'o', ':', 'k', 'Q']

/-- The heads that are not base station labels. -/
def hOther : List String :=
  ["c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- The other stems (guide, edge, reset, bridge, shear, the excursion label): a literal list. -/
def fRest : List String :=
  ["c43-r1-north[north17[bridge,e",
   "c43-r1-guide-in[e",
   "c43-r1-edge[guide,e",
   "c43-r1-guide-fork[e",
   "c43-r1-reset-start[e",
   "c43-r1-north[north17[bridge,o,o:kT",
   "c43-r1-guide-in[o,T",
   "c43-r1-edge[guide,o,T",
   "c43-r1-guide-fork[o,T",
   "c43-r1-north[north17[bridge,o,o:kD",
   "c43-r1-guide-in[o,D",
   "c43-r1-edge[guide,o,D",
   "c43-r1-guide-fork[o,D",
   "c43-r1-north[north17[bridge,o,o:kL",
   "c43-r1-guide-in[o,L",
   "c43-r1-edge[guide,o,L",
   "c43-r1-guide-fork[o,L",
   "c43-r1-reset-start[o,T",
   "c43-r1-reset-start[o,D",
   "c43-r1-reset-start[o,L",
   "c43-r1-reset-start[o,I",
   "c43-r1-reset-start[o,Q6SER-l",
   "c43-r1-reset-start[o,dormant-b",
   "c43-r1-reset-start[o,dormant-T",
   "c43-r1-reset-start[o,dormant-L",
   "c43-r1-edge[t",
   "c43-r1-edge[l",
   "c43-r1-edge[w",
   "c43-r1-edge[h",
   "c43-r1-edge[d",
   "c43-r1-reset-t",
   "c43-r1-reset-l",
   "c43-r1-reset-w",
   "c43-r1-reset-a",
   "c43-r1-reset-u",
   "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]

/-- The base stem of the `lo` HEAD labels: its tail `o,o:kQ6SER.HEAD,` shares `o,o:kQ` with the
heads and differs from the `lo` heads only after `Q6SER.`, so it is checked against the heads
directly. -/
def fHead : List String := ["c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,"]

/-- `ℓ` has a literal prefix separated from every head of `H`. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

/-- `ℓ` begins with a literal stem separated from every head of `H`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

/-- Parity and source state-root constructors of a separating north stem. -/
inductive StemTail where
  | even | travel | delay | lift

def StemTail.word : StemTail → String
  | .even => "e"
  | .travel => "o,o:kT"
  | .delay => "o,o:kD"
  | .lift => "o,o:kL"

end Tile.Construction.Family.OwnedFamF


