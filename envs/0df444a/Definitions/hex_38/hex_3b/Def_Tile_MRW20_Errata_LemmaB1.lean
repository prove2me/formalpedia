-- Prove2me | Definitions.hex_38.hex_3b.Def_Tile_MRW20_Errata_LemmaB1
-- name    : Tile_MRW20_Errata_LemmaB1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:38:20.510321+00:00
-- url     : https://prove2.me/theorems/383b2150-c155-4773-a82a-1630b04400ac
-- title:
--   Tile.MRW20.Errata.LemmaB1
-- statement:
--   MRW20 Lemma B.1 is false as printed.
--
--   Definition layer of module `Tile.MRW20.Errata.LemmaB1` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Errata/LemmaB1.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib
import Definitions.hex_2f.hex_8a.Def_Tile_Geometry_RealPlane_DirectionFrame
import Definitions.hex_97.hex_01.Def_Tile_Geometry_RealPlane_HopfThreeContinua
import Definitions.hex_a8.hex_0d.Def_Tile_Geometry_RealPlane_JordanBridge

namespace Tile.MRW20.Errata

open Set

abbrev Plane := ℝ × ℝ

/-- Translation of a planar set by `v`. -/
def shift (v : Plane) (S : Set Plane) : Set Plane :=
  (fun p => p + v) '' S

/-- The fixed reading of “overlap”: the two interiors meet. -/
def Overlap (S T : Set Plane) : Prop :=
  (interior S ∩ interior T).Nonempty

/-- The closed unit square with lower-left corner `(a,b)`. -/
def square (a b : ℝ) : Set Plane :=
  Icc a (a + 1) ×ˢ Icc b (b + 1)

/-- The three-square corner-connected counterexample. -/
def badS : Set Plane :=
  square 0 0 ∪ square 1 1 ∪ square 2 0

/-- The first translation vector in the counterexample. -/
def badV : Plane := (1, 0)

/-- The three open square interiors. -/
def uLow : Set Plane := Ioo 0 1 ×ˢ Ioo 0 1

def uMid : Set Plane := Ioo 1 2 ×ˢ Ioo 1 2

def uRight : Set Plane := Ioo 2 3 ×ˢ Ioo 0 1

end Tile.MRW20.Errata


