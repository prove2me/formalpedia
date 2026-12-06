-- Prove2me | Definitions.hex_2f.hex_8a.Def_Tile_Geometry_RealPlane_DirectionFrame
-- name    : Tile_Geometry_RealPlane_DirectionFrame
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:15:42.639204+00:00
-- url     : https://prove2.me/theorems/2f8aac20-2629-4c00-ba42-39257190b806
-- title:
--   Tile.Geometry.RealPlane.DirectionFrame
-- statement:
--   A frame for a nonzero translation vector.
--
--   Definition layer of module `Tile.Geometry.RealPlane.DirectionFrame` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/Geometry/RealPlane/DirectionFrame.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b7.hex_8f.Def_Tile_Geometry_RealPlane_TranslateChord

namespace Tile.Geometry.RealPlane.Hopf

open Set

/-- The squared Euclidean length, used only as an algebraic denominator. -/
def frameDenom (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem frameDenom_pos {v : Plane} (hv : v ≠ 0) : 0 < frameDenom v := by
  have hcoord : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext h.1 h.2)
  dsimp only [frameDenom]
  rcases hcoord with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.2]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1]

/-- Coordinate normalization along `v`, with its explicit continuous inverse. -/
noncomputable def directionFrame (v : Plane) (hv : v ≠ 0) : Plane ≃ₜ Plane where
  toFun p := ((v.1 * p.1 + v.2 * p.2) / frameDenom v,
    (v.1 * p.2 - v.2 * p.1) / frameDenom v)
  invFun p := (v.1 * p.1 - v.2 * p.2, v.2 * p.1 + v.1 * p.2)
  left_inv p := by
    have hd : frameDenom v ≠ 0 := ne_of_gt (frameDenom_pos hv)
    dsimp only [frameDenom] at hd
    apply Prod.ext <;> dsimp [frameDenom] <;> field_simp [hd] <;> ring
  right_inv p := by
    have hd : frameDenom v ≠ 0 := ne_of_gt (frameDenom_pos hv)
    dsimp only [frameDenom] at hd
    apply Prod.ext <;> dsimp [frameDenom] <;> field_simp [hd] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem directionFrame_apply (v : Plane) (hv : v ≠ 0) (p : Plane) :
    directionFrame v hv p =
      ((v.1 * p.1 + v.2 * p.2) / frameDenom v,
        (v.1 * p.2 - v.2 * p.1) / frameDenom v) := rfl

end Tile.Geometry.RealPlane.Hopf


