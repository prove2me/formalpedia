-- Prove2me | Definitions.hex_b7.hex_8f.Def_Tile_Geometry_RealPlane_TranslateChord
-- name    : Tile_Geometry_RealPlane_TranslateChord
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:13:54.843538+00:00
-- url     : https://prove2.me/theorems/b78f2ed7-f153-4da5-9d6e-cc499b9aeb82
-- title:
--   Tile.Geometry.RealPlane.TranslateChord
-- statement:
--   Algebra of missing translate chords.
--
--   Definition layer of module `Tile.Geometry.RealPlane.TranslateChord` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/RealPlane/TranslateChord.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_21.hex_78.Def_Tile_Geometry_RealPlane_PolyPath

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The translate of a set by a vector, with no closure or interior operation. -/
def translate (v : Plane) (S : Set Plane) : Set Plane := (fun p => p + v) '' S

@[simp] theorem mem_translate {S : Set Plane} {v p : Plane} :
    p ∈ translate v S ↔ ∃ q ∈ S, q + v = p := Iff.rfl

/-- A positive length is missing when the set misses its translate in that direction. -/
def MissingLength (S : Set Plane) (v : Plane) (a : ℝ) : Prop :=
  0 < a ∧ Disjoint S (translate (a • v) S)

end Tile.Geometry.RealPlane.Hopf


